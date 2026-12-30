/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Braided
public import TauCeti.CategoryTheory.Triangulated.BalmerSpectrum.Map
public import TauCeti.CategoryTheory.Triangulated.Karoubi.Monoidal
import TauCeti.CategoryTheory.ObjectProperty.Map
import TauCeti.CategoryTheory.Triangulated.Dense
import TauCeti.CategoryTheory.Triangulated.ThickTensor.Dense

/-!
# The Balmer spectrum of a dense subcategory and of the idempotent completion

Let `D` be braided, with additive functors `X ⊗ -` that commute with the shifts, and let `F : C ⥤ D`
be a fully faithful monoidal triangle functor such that every object of `D` is a retract of an
object in the image of `F`. Then `F` induces a homeomorphism from the Balmer spectrum of `D` to that
of `C`. The prime of `D` that corresponds to a prime `P` of `C` consists of the
retracts of the objects `F.obj X` with `X` in `P`.

The main example is the embedding of a tensor triangulated category in its idempotent completion:
the Balmer spectrum does not see the difference between the two.

The injectivity and the comparison of the topologies use that `Y ⊞ Y⟦1⟧` is in the image of `F` for
every object `Y` of `D`, and has the same support as `Y`. The surjectivity uses that the retracts of
the objects `F.obj X` with `X` in a prime form a prime
(`CategoryTheory.ObjectProperty.isPrimeThickTensorIdeal_retractClosure_map`).

## Main declarations

* `TauCeti.Spc.homeomorphOfDense`: the homeomorphism for a dense subcategory;
* `TauCeti.Spc.homeomorphKaroubi`: the homeomorphism for the idempotent completion;
* `TauCeti.Spc.image_homeomorphOfDense_supp` and `TauCeti.Spc.image_homeomorphKaroubi_supp`: the
  effect of these homeomorphisms on supports.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Remark 3.12, Proposition 3.13 and Corollary 3.14.
-/

public section

open CategoryTheory Limits MonoidalCategory ObjectProperty Pretriangulated Set

namespace TauCeti.Spc

section Dense

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.Full]
  (hF : F.essImage.retractClosure = ⊤)

include hF

omit [MonoidalCategory C] in
/-- If every object of `D` is a retract of an object in the image of a full triangle functor `F`,
then every support in `Spc D` is the support of an object `F.obj X`. -/
theorem exists_supp_obj_eq_of_retractClosure_essImage_eq_top (Y : D) :
    ∃ X : C, supp (F.obj X) = supp Y := by
  obtain ⟨X, ⟨e⟩⟩ := F.essImage.prop_biprod_shift_one_of_retractClosure (X := Y) (hF ▸ trivial)
  exact ⟨X, by rw [supp_congr e, supp_biprod, supp_shift, union_self]⟩

variable [F.Monoidal] [F.Faithful] [BraidedCategory D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).Additive]

/-- Every prime of a dense full subcategory of a braided category, with additive functors `X ⊗ -`
that commute with the shifts, is the inverse image of a prime of the ambient category. -/
theorem comap_surjective_of_retractClosure_essImage_eq_top : Function.Surjective (comap F) :=
  fun P ↦ ⟨⟨_, P.asIdeal.isPrimeThickTensorIdeal_retractClosure_map F hF⟩, Spc.ext <| by
    ext X
    simp⟩

/-- **The Balmer spectrum of a dense subcategory** (Balmer 2005, Proposition 3.13). Let
`D` be braided, with additive functors `X ⊗ -` that commute with the shifts, and let `F : C ⥤ D` be
a fully faithful monoidal triangle functor such that every object of `D` is a retract of an object
in the image of `F`. Then the map `comap F` of Balmer spectra is a homeomorphism. -/
noncomputable def homeomorphOfDense : Spc D ≃ₜ Spc C :=
  (isEmbedding_comap_of_forall_exists_supp_eq F
    (exists_supp_obj_eq_of_retractClosure_essImage_eq_top F hF)).toHomeomorphOfSurjective
    (comap_surjective_of_retractClosure_essImage_eq_top F hF)

@[simp]
lemma coe_homeomorphOfDense : ⇑(homeomorphOfDense F hF) = comap F := (rfl)

/-- The prime of `D` that corresponds to a prime `P` of the dense subcategory `C` consists of the
retracts of the images of the objects of `P`. -/
lemma homeomorphOfDense_symm_apply_asIdeal (P : Spc C) :
    ((homeomorphOfDense F hF).symm P).asIdeal = (P.asIdeal.map F).retractClosure := by
  let Q : Spc D := ⟨_, P.asIdeal.isPrimeThickTensorIdeal_retractClosure_map F hF⟩
  have hQ : homeomorphOfDense F hF Q = P := Spc.ext <| by
    ext X
    simp [Q]
  rw [← hQ, Homeomorph.symm_apply_apply, hQ]

/-- The prime of `D` that corresponds to a prime `P` of the dense subcategory `C` contains the image
of an object exactly when `P` contains the object. -/
@[simp]
lemma homeomorphOfDense_symm_apply_asIdeal_obj (P : Spc C) (X : C) :
    ((homeomorphOfDense F hF).symm P).asIdeal (F.obj X) ↔ P.asIdeal X := by
  rw [homeomorphOfDense_symm_apply_asIdeal, prop_retractClosure_map_obj_iff]

/-- The homeomorphism for a dense subcategory takes the support of the image of an object to the
support of the object. -/
lemma image_homeomorphOfDense_supp (X : C) :
    homeomorphOfDense F hF '' supp (F.obj X) = supp X := by
  rw [coe_homeomorphOfDense, ← preimage_comap_supp,
    image_preimage_eq _ (comap_surjective_of_retractClosure_essImage_eq_top F hF)]

end Dense

section Karoubi

open Idempotents

variable (C : Type*) [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [BraidedCategory C] [∀ X : C, (tensorLeft X).CommShift ℤ]
  [∀ {X Y : C} (f : X ⟶ Y), NatTrans.CommShift ((curriedTensor C).map f) ℤ]
  [∀ X : C, (tensorLeft X).Additive]

/-- **The Balmer spectrum of the idempotent completion** (Balmer 2005, Corollary 3.14). The
embedding of a tensor triangulated category in its idempotent completion induces a homeomorphism of
Balmer spectra. -/
noncomputable def homeomorphKaroubi : Spc (Karoubi C) ≃ₜ Spc C :=
  homeomorphOfDense (toKaroubi C) Karoubi.retractClosure_essImage_toKaroubi_eq_top

@[simp]
lemma coe_homeomorphKaroubi : ⇑(homeomorphKaroubi C) = comap (toKaroubi C) := (rfl)

/-- The prime of `Karoubi C` that corresponds to a prime `P` of `C` consists of the direct factors
of the objects of `P`. -/
lemma homeomorphKaroubi_symm_apply_asIdeal (P : Spc C) :
    ((homeomorphKaroubi C).symm P).asIdeal = (P.asIdeal.map (toKaroubi C)).retractClosure :=
  homeomorphOfDense_symm_apply_asIdeal _ _ P

/-- The prime of `Karoubi C` that corresponds to a prime `P` of `C` contains an object of `C`
exactly when `P` does. -/
@[simp]
lemma homeomorphKaroubi_symm_apply_asIdeal_obj (P : Spc C) (X : C) :
    ((homeomorphKaroubi C).symm P).asIdeal ((toKaroubi C).obj X) ↔ P.asIdeal X :=
  homeomorphOfDense_symm_apply_asIdeal_obj _ _ P X

/-- The homeomorphism for the idempotent completion takes the support of an object of `C` in
`Spc (Karoubi C)` to its support in `Spc C`. -/
lemma image_homeomorphKaroubi_supp (X : C) :
    homeomorphKaroubi C '' supp ((toKaroubi C).obj X) = supp X :=
  image_homeomorphOfDense_supp _ _ X

end Karoubi

end TauCeti.Spc
