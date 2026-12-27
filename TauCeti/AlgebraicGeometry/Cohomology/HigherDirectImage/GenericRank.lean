/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Restrict
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GenericFrame
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Alteration.GenericFiniteness
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Local

/-!
# The support and the generic rank of higher direct images

Let `f : X ⟶ Y` be a morphism of schemes and `M` a sheaf of modules on `X`. The higher direct images
`R^q f_* M` are supported in the closure of the image of `f`
(`AlgebraicGeometry.Scheme.Hom.setOf_nontrivial_stalk_higherDirectImage_subset`). If `M` is
quasi-coherent, then for `q > 0` they vanish at each point with a neighbourhood over which `f` is
affine (`AlgebraicGeometry.Scheme.Hom.subsingleton_stalk_higherDirectImage_succ`).

Now let `f` be a proper dominant morphism of integral schemes for which `K(X)` is a finite extension
of `K(Y)`. Then `f` is finite over a neighbourhood of the generic point of `Y`, so `R^q f_* M` has
generic rank zero for quasi-coherent `M` and `q > 0`
(`AlgebraicGeometry.Scheme.Hom.genericRank_higherDirectImage_succ`). The generic rank of
`f_* 𝒪_X` is the degree `[K(X) : K(Y)]`
(`AlgebraicGeometry.Scheme.Hom.genericRank_pushforward_unit`).

## References

* [Stacks Project, Lemma 33.45.7 (Tag 0BET)](https://stacks.math.columbia.edu/tag/0BET), whose
  proof uses these facts.
-/

public section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- If the `q`-th higher direct image along the restriction of `f` over an open `U` vanishes, then
so do the stalks of `R^q f_* M` at the points of `U`. -/
private lemma subsingleton_stalk_higherDirectImage_of_isZero (M : X.Modules) (q : ℕ) {U : Y.Opens}
    (h : IsZero (((f ∣_ U).higherDirectImage q).obj (M.restrict (f ⁻¹ᵁ U).ι))) {y : Y}
    (hy : y ∈ U) : Subsingleton (((f.higherDirectImage q).obj M).presheaf.stalk y) := by
  have h0 : IsZero (((f.higherDirectImage q).obj M).restrict U.ι) :=
    h.of_iso ((f.higherDirectImageRestrictIso U q).app M)
  have := (Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).1 h0 ⟨y, hy⟩
  exact (Scheme.Modules.restrictStalkAddEquiv U.ι ((f.higherDirectImage q).obj M)
    ⟨y, hy⟩).symm.injective.subsingleton

/-- The higher direct images of a sheaf of modules along `f` are supported in the closure of the
image of `f`. -/
theorem setOf_nontrivial_stalk_higherDirectImage_subset (M : X.Modules) (q : ℕ) :
    {y : Y | Nontrivial (((f.higherDirectImage q).obj M).presheaf.stalk y)} ⊆
      closure (Set.range f) := by
  intro y hy
  by_contra hyf
  let U : Y.Opens := ⟨(closure (Set.range f))ᶜ, isClosed_closure.isOpen_compl⟩
  have : IsEmpty (f ⁻¹ᵁ U) := ⟨fun x ↦ x.property (subset_closure ⟨x.val, rfl⟩)⟩
  exact (not_nontrivial_iff_subsingleton.2 (f.subsingleton_stalk_higherDirectImage_of_isZero M q
    ((f ∣_ U).isZero_higherDirectImage_of_isEmpty _ q) (U := U) hyf)) hy

/-- If `f` is affine over an open `U`, the stalks of the positive higher direct images of a
quasi-coherent module along `f` vanish at the points of `U`. -/
theorem subsingleton_stalk_higherDirectImage_succ (M : X.Modules) [M.IsQuasicoherent] (q : ℕ)
    {U : Y.Opens} [IsAffineHom (f ∣_ U)] {y : Y} (hy : y ∈ U) :
    Subsingleton (((f.higherDirectImage (q + 1)).obj M).presheaf.stalk y) :=
  f.subsingleton_stalk_higherDirectImage_of_isZero M (q + 1)
    ((f ∣_ U).isZero_higherDirectImage_succ_of_isAffineHom _ q) hy

variable [IsIntegral X] [IsIntegral Y] [IsProper f] [IsDominant f]
  (hf : f.functionFieldMap.hom.Finite)

include hf

/-- **Positive higher direct images along a generically finite morphism have generic rank zero.**
Let `f : X ⟶ Y` be a proper dominant morphism of integral schemes such that `K(X)` is a finite
extension of `K(Y)`. Then `R^{q+1} f_* M` has generic rank zero for every quasi-coherent `M`. -/
theorem genericRank_higherDirectImage_succ (M : X.Modules) [M.IsQuasicoherent] (q : ℕ) :
    ((f.higherDirectImage (q + 1)).obj M).genericRank = 0 := by
  obtain ⟨V, hV, _⟩ :=
    f.exists_isFinite_morphismRestrict_of_isIntegral_functionFieldMap hf.to_isIntegral
  have := f.subsingleton_stalk_higherDirectImage_succ M q hV
  exact Scheme.Modules.genericRank_eq_zero_of_subsingleton _

/-- **The generic rank of the direct image of the structure sheaf is the degree.** Let `f : X ⟶ Y`
be a proper dominant morphism of integral schemes such that `K(X)` is a finite extension of `K(Y)`.
Then `f_* 𝒪_X` has generic rank `[K(X) : f^* K(Y)]`. -/
theorem genericRank_pushforward_unit :
    ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).genericRank =
      Module.finrank f.functionFieldMap.hom.fieldRange X.functionField := by
  obtain ⟨V, hV, _⟩ :=
    f.exists_isFinite_morphismRestrict_of_isIntegral_functionFieldMap hf.to_isIntegral
  obtain ⟨U, hU, hηU, hUV⟩ := exists_isAffineOpen_mem_and_subset hV
  -- `f` is finite over `U`, so `f⁻¹ U` is affine.
  have : IsFinite (f ∣_ U) := f.isFinite_morphismRestrict_of_le hUV
  have : IsAffine U := hU
  have hfU : IsAffineOpen (f ⁻¹ᵁ U) := isAffine_of_isAffineHom (f ∣_ U)
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have : (𝟙_ X.Modules).IsQuasicoherent :=
    inferInstanceAs ((SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent)
  have := Scheme.Modules.isQuasicoherent_pushforward (𝟙_ X.Modules) f
  have h : letI := (f.app U).hom.toAlgebra
      Module.finrank Γ(Y, U) Γ(X, f ⁻¹ᵁ U) =
        ((Scheme.Modules.pushforward f).obj (𝟙_ X.Modules)).genericRank := by
    let := (f.app U).hom.toAlgebra
    rw [Scheme.Modules.genericRank_eq_finrank_sections _ hU hηU,
      (Scheme.Modules.pushforwardUnitSectionsLinearEquiv f U).finrank_eq]
  rw [f.app_eq_appLE] at h
  rw [← h, f.finrank_appLE_eq_finrank_fieldRange_functionFieldMap_of_isAffineOpen hU hfU]

end AlgebraicGeometry.Scheme.Hom
