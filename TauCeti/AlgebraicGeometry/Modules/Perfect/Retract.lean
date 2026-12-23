/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
import TauCeti.Algebra.Homology.DerivedCategory.IdempotentComplete
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Retract
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.CategoryTheory.Retract.Basic

/-!
# Perfect objects on a scheme form a thick, idempotent-complete subcategory

Let `X` be an arbitrary scheme. A retract in `D(𝒪_X)` of a perfect object is perfect, so with the
closure properties of `TauCeti/AlgebraicGeometry/Modules/Perfect/Basic.lean` the perfect objects
form a thick subcategory of `D(𝒪_X)`. The derived category `D(𝒪_X)` has countable coproducts, so
its idempotents split; hence they split in the category of perfect objects too. The splitting
takes place in the derived category: an idempotent chain endomorphism of a strictly perfect complex
up to homotopy is not claimed to split as a chain map.

Closure under retracts is local. On an affine open `W` carrying a strictly perfect representative,
a perfect object is the derived tilde of a perfect object of `D(Γ(X, W))`, and the derived tilde is
fully faithful. Its essential image is closed under retracts because idempotents split in
`D(Γ(X, W))`, which reduces the claim to perfect complexes of modules
(`TauCeti.DerivedDeRham.IsPerfect.of_retract`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.isPerfect_of_retract`: a retract of a perfect object is
  perfect; the instance `ObjectProperty.IsStableUnderRetracts (isPerfect X)` records it. By
  `CategoryTheory.ObjectProperty.prop_biprod_iff`, a direct sum is then perfect exactly when both
  summands are.
* The instance `IsIdempotentComplete (isPerfect X).FullSubcategory`.

## References

* [Stacks Project, Tag 08CS](https://stacks.math.columbia.edu/tag/08CS), summands of perfect
  objects.
* [Stacks Project, Tag 05QW](https://stacks.math.columbia.edu/tag/05QW), splitting idempotents by
  countable coproducts.
* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived
  categories*, The Grothendieck Festschrift III (1990), Proposition 2.2.13.
-/

public section

open CategoryTheory Limits DerivedCategory

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry.Coherent

universe w u

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- **A retract of a perfect object of `D(𝒪_X)` is perfect.** -/
theorem isPerfect_of_retract {E F : DerivedCategory X.Modules} (hF : isPerfect X F)
    (r : Retract E F) : isPerfect X E := by
  -- An affine open cover on whose members `F` has strictly perfect representatives.
  let (U : X.Opens) : HasDerivedCategory U.toScheme.Modules := HasDerivedCategory.standard _
  choose W hW hxW P hP he using exists_isAffineOpen_of_isPerfect hF
  refine (isPerfect_iff_of_isOpenCover (U := W) (.mk (eq_top_iff.2 fun x _ ↦
    TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxW x⟩)) E).2 fun x ↦ ?_
  let := HasDerivedCategory.standard (Spec Γ(X, W x)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, W x))
  -- On `Spec Γ(X, W x)`, `F` is the derived tilde of a perfect `M`, so `E` is that of a retract.
  obtain ⟨M, hM, ⟨e⟩⟩ := (hW x).exists_isPerfect_iso_derivedRestrict_fromSpec (hP x) (he x).some
  let T := (tilde.functor Γ(X, W x)).mapDerivedCategory
  let r' := (r.map (hW x).fromSpec.derivedRestrict).trans (Retract.ofIso e.symm)
  obtain ⟨N, ⟨e'⟩⟩ := T.essImage.prop_of_retract r' (T.obj_mem_essImage M)
  have hN := hM.of_retract
    ((fullyFaithfulMapDerivedCategoryTildeFunctor _).preimageRetract ((Retract.ofIso e').trans r'))
  have hE := (isPerfect _).prop_of_iso e' (isPerfect_mapDerivedCategory_tilde_obj hN)
  exact (isPerfect _).prop_of_iso
    ((Scheme.Hom.derivedRestrictComp _ _ _ (hW x).isoSpec_hom_fromSpec).app E)
    (isPerfect_derivedRestrict (hW x).isoSpec.hom hE)

/-- The perfect objects of `D(𝒪_X)` are closed under retracts: they form a thick subcategory. -/
instance : (isPerfect X).IsStableUnderRetracts where
  of_retract r hF := isPerfect_of_retract hF r

/-- **The category of perfect objects of `D(𝒪_X)` is idempotent complete.** -/
instance : IsIdempotentComplete (isPerfect X).FullSubcategory :=
  (isPerfect X).isIdempotentComplete_fullSubcategory

end AlgebraicGeometry.Scheme.Modules
