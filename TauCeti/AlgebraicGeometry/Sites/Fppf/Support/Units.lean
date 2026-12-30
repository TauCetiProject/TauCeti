/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support
import TauCeti.AlgebraicGeometry.AffineScheme.Basic

/-!
# Units on the complement and degree-one cohomology with supports

Let `T` be an `S`-scheme and `Z` a closed subset of `T`. The long exact sequence of the pair
`(T, T ∖ Z)` with coefficients in `𝔾_m` contains the segment

`Γ(T, 𝒪_T)ˣ ⟶ Γ(T ∖ Z, 𝒪_T)ˣ ⟶ H¹_Z(T, 𝔾_m) ⟶ H¹(T, 𝔾_m)`.

This file writes its connecting map on units. A unit on `T ∖ Z` has trivial class exactly when it
extends to a unit on `T`. A class comes from a unit exactly when its image in `H¹(T, 𝔾_m)` is zero,
so every class does when `H¹(T, 𝔾_m) = 0`.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.unitsδ`: the class in `H¹_Z(T, 𝔾_m)` of a unit
  on `T ∖ Z`;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.unitsδ_eq_zero_iff`: its kernel;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.specRestrict` and
  `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.unitsδ_spec_eq_zero_iff`: for `T = Spec R`,
  the restriction of elements of `R` to `T ∖ Z`, and the kernel in terms of units of `R`;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.exact_unitsδ_toFppfCohomology`: its image;
* `AlgebraicGeometry.Scheme.fppfCohomologyWithSupport.unitsδ_surjective`: surjectivity when
  `H¹(T, 𝔾_m)` vanishes.
-/

public section

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.fppfCohomologyWithSupport

variable {S : Scheme.{u}} (T : Over S) (Z : Closeds T.left)

/-- The class in `H¹_Z(T, 𝔾_m)` of a unit on `T ∖ Z`: the connecting map of the long exact sequence
of the pair `(T, T ∖ Z)`. -/
noncomputable def unitsδ :
    Additive Γ((overOpens T Z.compl).left, ⊤)ˣ →+
      fppfCohomologyWithSupport ((fppfSheafLift S).obj (Gm S)) T Z 1 :=
  (δ ((fppfSheafLift S).obj (Gm S)) T Z (add_zero 1)).comp
    (fppfCohomology.unitsAddEquivZero (overOpens T Z.compl))

/-- The class of a unit is the image under the connecting map of the corresponding degree-zero
class. -/
lemma unitsδ_apply (u : Additive Γ((overOpens T Z.compl).left, ⊤)ˣ) :
    unitsδ T Z u =
      δ ((fppfSheafLift S).obj (Gm S)) T Z (add_zero 1)
        (fppfCohomology.unitsAddEquivZero (overOpens T Z.compl) u) :=
  (rfl)

variable {T Z}

/-- A unit on `T ∖ Z` has trivial class in `H¹_Z(T, 𝔾_m)` exactly when it extends to a unit
on `T`. -/
theorem unitsδ_eq_zero_iff {u : Γ((overOpens T Z.compl).left, ⊤)ˣ} :
    unitsδ T Z (Additive.ofMul u) = 0 ↔
      ∃ v : Γ(T.left, ⊤)ˣ, Units.map (overOpensι T Z.compl).left.appTop.hom v = u := by
  rw [unitsδ_apply, fppfCohomology.unitsAddEquivZero_apply, exact_restrict_δ _ T Z (add_zero 1)]
  constructor
  · rintro ⟨x, hx⟩
    rw [AddEquiv.eq_symm_apply, fppfCohomology.zeroEquiv_restrict, fppfSheafLift_Gm_map_apply,
      EmbeddingLike.apply_eq_iff_eq, ULift.up_inj, EmbeddingLike.apply_eq_iff_eq] at hx
    exact ⟨_, hx⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(fppfCohomology.zeroEquiv _ T).symm
      (fppfSheafLiftGmObjEquiv S T (ULift.up (Additive.ofMul v))), ?_⟩
    rw [AddEquiv.eq_symm_apply, fppfCohomology.zeroEquiv_restrict, AddEquiv.apply_symm_apply,
      fppfSheafLift_Gm_map_apply, AddEquiv.symm_apply_apply, toMul_ofMul]

variable (T Z) in
/-- A class in `H¹_Z(T, 𝔾_m)` is the class of a unit on `T ∖ Z` exactly when its image in
`H¹(T, 𝔾_m)` is zero. -/
theorem exact_unitsδ_toFppfCohomology :
    Function.Exact (unitsδ T Z) (toFppfCohomology ((fppfSheafLift S).obj (Gm S)) T Z 1) :=
  fun x ↦ by
    rw [exact_δ_toFppfCohomology _ T Z (add_zero 1) x, unitsδ, AddMonoidHom.coe_comp,
      AddMonoidHom.coe_ofClass, (fppfCohomology.unitsAddEquivZero _).surjective.range_comp]

/-- If `H¹(T, 𝔾_m) = 0`, every class in `H¹_Z(T, 𝔾_m)` is the class of a unit on `T ∖ Z`. -/
theorem unitsδ_surjective
    [Subsingleton (fppfCohomology ((fppfSheafLift S).obj (Gm S)) T 1)] :
    Function.Surjective (unitsδ T Z) := fun x ↦
  (exact_unitsδ_toFppfCohomology T Z x).1 (Subsingleton.elim _ _)

/-! ### Affine schemes -/

section Spec

variable {R : Type u} [CommRing R] (f : Spec (.of R) ⟶ S) (Z : Closeds (Over.mk f).left)

/-- For `T = Spec R`, the ring homomorphism restricting an element of `R`, as a function on `T`, to
the complement of a closed subset `Z`. -/
noncomputable def specRestrict : R →+* Γ((overOpens (Over.mk f) Z.compl).left, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ (overOpensι (Over.mk f) Z.compl).left.appTop).hom

lemma specRestrict_def :
    specRestrict f Z =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (overOpensι (Over.mk f) Z.compl).left.appTop).hom :=
  (rfl)

/-- If the complement of `Z` in `Spec R` is the basic open subset `D(r)`, then the functions on it
are the localization `R[1/r]`, through `specRestrict`. -/
lemma isLocalization_away_specRestrict {r : R} (hZ : Z.compl = PrimeSpectrum.basicOpen r) :
    letI := (specRestrict f Z).toAlgebra
    IsLocalization.Away r Γ((overOpens (Over.mk f) Z.compl).left, ⊤) :=
  -- `(overOpensι (Over.mk f) Z.compl).left` is by definition the inclusion `Z.compl.ι`, so
  -- `specRestrict f Z` is by definition `(ΓSpecIso _).inv ≫ Z.compl.ι.appTop` and the algebra
  -- structures of the two statements agree
  TauCeti.AlgebraicGeometry.Spec.isLocalization_away_of_eq_basicOpen hZ

variable {f Z}

/-- For `T = Spec R`, a unit on `T ∖ Z` has trivial class in `H¹_Z(T, 𝔾_m)` exactly when it is the
restriction of a unit of `R`. -/
theorem unitsδ_spec_eq_zero_iff {u : Γ((overOpens (Over.mk f) Z.compl).left, ⊤)ˣ} :
    unitsδ (Over.mk f) Z (Additive.ofMul u) = 0 ↔
      ∃ r : Rˣ, Units.map (specRestrict f Z : R →* _) r = u := by
  let e : Rˣ ≃* Γ((Over.mk f).left, ⊤)ˣ :=
    Units.mapEquiv (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.toMulEquiv
  rw [unitsδ_eq_zero_iff]
  -- by the definitions of `specRestrict` and `e`, both sides apply `(ΓSpecIso _).inv` and then
  -- `appTop` to the unit `r`
  exact e.surjective.exists.trans (exists_congr fun r ↦ Eq.congr_left (Units.ext rfl))

end Spec

end AlgebraicGeometry.Scheme.fppfCohomologyWithSupport
