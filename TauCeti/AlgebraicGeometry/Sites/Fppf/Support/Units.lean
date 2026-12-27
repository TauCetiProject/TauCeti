/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Support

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
    ((AddEquiv.ulift.symm.trans (fppfSheafLiftGmObjEquiv S (overOpens T Z.compl))).trans
      (fppfCohomology.zeroEquiv ((fppfSheafLift S).obj (Gm S)) (overOpens T Z.compl)).symm)

/-- The class of a unit is the image under the connecting map of the corresponding degree-zero
class. -/
lemma unitsδ_apply (u : Additive Γ((overOpens T Z.compl).left, ⊤)ˣ) :
    unitsδ T Z u =
      δ ((fppfSheafLift S).obj (Gm S)) T Z (add_zero 1)
        ((fppfCohomology.zeroEquiv ((fppfSheafLift S).obj (Gm S)) (overOpens T Z.compl)).symm
          (fppfSheafLiftGmObjEquiv S (overOpens T Z.compl) (ULift.up u))) :=
  (rfl)

variable {T Z}

/-- A unit on `T ∖ Z` has trivial class in `H¹_Z(T, 𝔾_m)` exactly when it extends to a unit
on `T`. -/
theorem unitsδ_eq_zero_iff {u : Γ((overOpens T Z.compl).left, ⊤)ˣ} :
    unitsδ T Z (Additive.ofMul u) = 0 ↔
      ∃ v : Γ(T.left, ⊤)ˣ, Units.map (overOpensι T Z.compl).left.appTop.hom v = u := by
  rw [unitsδ_apply, exact_restrict_δ _ T Z (add_zero 1)]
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
    rw [exact_δ_toFppfCohomology _ T Z (add_zero 1) x]
    -- `unitsδ` is `δ` composed with this identification of units with degree-zero classes
    let e := (AddEquiv.ulift.symm.trans (fppfSheafLiftGmObjEquiv S (overOpens T Z.compl))).trans
      (fppfCohomology.zeroEquiv ((fppfSheafLift S).obj (Gm S)) (overOpens T Z.compl)).symm
    exact e.surjective.exists (p := fun y ↦ δ _ T Z (add_zero 1) y = x)

/-- If `H¹(T, 𝔾_m) = 0`, every class in `H¹_Z(T, 𝔾_m)` is the class of a unit on `T ∖ Z`. -/
theorem unitsδ_surjective
    [Subsingleton (fppfCohomology ((fppfSheafLift S).obj (Gm S)) T 1)] :
    Function.Surjective (unitsδ T Z) := fun x ↦
  (exact_unitsδ_toFppfCohomology T Z x).1 (Subsingleton.elim _ _)

end AlgebraicGeometry.Scheme.fppfCohomologyWithSupport
