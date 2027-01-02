/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.CategoryTheory.Triangulated.VerdierLocalization

/-!
# Complexes of module sheaves supported on a closed subset

Let `Z` be a closed subset of a scheme `X`. An object of the derived category `D(𝒪_X)` of sheaves of
modules is *supported on `Z`* if its restriction to the open complement `X ∖ Z` is zero
(`AlgebraicGeometry.Scheme.Modules.derivedSupportedOn`). Equivalently, the supports
`{x | Hⁿ(E)_x ≠ 0}` of its cohomology sheaves are contained in `Z`. The condition depends on `Z`
as a subset only. It needs no finiteness of `X` or of `X ∖ Z`, and no quasi-coherence.

The objects supported on `Z` form a triangulated subcategory of `D(𝒪_X)` stable under direct
summands. Intersecting it with the perfect objects gives the category `Perf_Z(X)` of
`TauCeti.AlgebraicGeometry.Modules.Perfect.Support`. For quasi-compact `X`, this is the triangulated
category underlying the K-theory of `X` with supports in `Z`.

## Main results

* `Scheme.Hom.derivedSupportedOn_iff_isZero_derivedRestrict`: the restriction may be taken along any
  open immersion with image `X ∖ Z`, and in any model of its derived category. As an equality of
  object properties this is `Scheme.Hom.derivedSupportedOn_eq_kernel_derivedRestrict`.
* `derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset`: the description by the
  supports of the cohomology sheaves.
* `derivedSupportedOn_inf`, `derivedSupportedOn_top`, `derivedSupportedOn_bot_iff`: being supported
  on `Z` and on `W` is being supported on `Z ∩ W`, every object is supported on `X`, and only zero
  objects are supported on `∅`.
* `Scheme.Hom.derivedSupportedOn_derivedPullback`: for an arbitrary morphism `f : Y ⟶ X`, the
  derived pullback `Lf^*` of an object supported on `Z` is supported on `f⁻¹ Z`.
* `derivedSupportedOn_derivedTensor`: the derived tensor product of objects supported on `Z` and on
  `W` is supported on `Z ∩ W`.
* `derivedSupportedOn_obj₃_iff_isIso_derivedRestrict_map_mor₁`: the cone of a morphism is supported
  on `Z` if and only if the morphism is an isomorphism on `X ∖ Z`.
* `derivedSupportedOn_cone_globalSectionsSmul`: the cone of multiplication by a global function `s`
  on a module is supported on the zero locus of `s`.

On `Spec A`, the supports of complexes `M~` are described in
`TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Support`.

## References

* R. W. Thomason and T. Trobaugh, *Higher algebraic K-theory of schemes and of derived
  categories*, The Grothendieck Festschrift III (1990), Definition 3.1, and 3.14–3.15 for pullback
  and tensor products.
* [Stacks Project, Definition 36.6.1](https://stacks.math.columbia.edu/tag/08DA).
-/

public section

open CategoryTheory Limits DerivedCategory MonoidalCategory Pretriangulated TopologicalSpace

universe w w' u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]

/-- The objects `E` of `D(𝒪_X)` **supported on a closed subset** `Z`: those whose restriction to the
open complement of `Z` is zero. Here `D(𝒪_{X ∖ Z})` is Mathlib's standard model
`HasDerivedCategory.standard`; by `Scheme.Hom.derivedSupportedOn_iff_isZero_derivedRestrict` any
other model gives the same objects. -/
def derivedSupportedOn (Z : Closeds X) : ObjectProperty (DerivedCategory X.Modules) :=
  letI := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  (Scheme.Opens.ι Z.compl).derivedRestrict.kernel

variable {Z W : Closeds X} {E F : DerivedCategory X.Modules}

/-- The restriction of `E` along an open immersion `j` whose image is the complement of `Z` is zero
if and only if the supports of the cohomology sheaves of `E` are contained in `Z`. -/
private theorem isZero_derivedRestrict_iff (j : Y ⟶ X) [IsOpenImmersion j]
    (hj : j.opensRange = Z.compl) :
    IsZero (j.derivedRestrict.obj E) ↔ ∀ n : ℤ,
      {x : X | Nontrivial (((homologyFunctor X.Modules n).obj E).presheaf.stalk x)} ⊆ Z :=
  (Functor.isZero_mapDerivedCategory_obj_iff _ E).trans <|
    forall_congr' fun _ ↦ isZero_restrict_iff_setOf_nontrivial_stalk_subset _ j hj

/-- An object of `D(𝒪_X)` is supported on `Z` if and only if the supports of its cohomology sheaves
are contained in `Z`. -/
theorem derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset :
    derivedSupportedOn Z E ↔ ∀ n : ℤ,
      {x : X | Nontrivial (((homologyFunctor X.Modules n).obj E).presheaf.stalk x)} ⊆ Z := by
  let := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  rw [derivedSupportedOn, Functor.kernel, ObjectProperty.prop_inverseImage_iff]
  exact isZero_derivedRestrict_iff _ (Scheme.Opens.opensRange_ι _)

/-- An object of `D(𝒪_X)` is supported on `Z` if and only if the stalks of its cohomology sheaves
vanish outside `Z`. -/
theorem derivedSupportedOn_iff_forall_subsingleton_stalk_homology :
    derivedSupportedOn Z E ↔ ∀ (n : ℤ), ∀ x ∉ Z,
      Subsingleton (((homologyFunctor X.Modules n).obj E).presheaf.stalk x) := by
  simp only [derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset,
    setOf_nontrivial_stalk_subset_iff, SetLike.mem_coe]

/-- An object supported on `Z` restricts to zero along every open immersion whose image misses
`Z`. -/
theorem isZero_derivedRestrict_of_derivedSupportedOn (hE : derivedSupportedOn Z E) (j : Y ⟶ X)
    [IsOpenImmersion j] (hj : ∀ y, j y ∉ Z) : IsZero (j.derivedRestrict.obj E) :=
  (j.isZero_derivedRestrict_iff_forall_subsingleton_stalk_homology E).2 fun n y ↦
    derivedSupportedOn_iff_forall_subsingleton_stalk_homology.1 hE n _ (hj y)

/-- Support on `Z` may be tested on any open immersion `j` whose image is the complement of `Z`, and
in any model of the derived category of its source. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.derivedSupportedOn_iff_isZero_derivedRestrict
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j.opensRange = Z.compl) :
    derivedSupportedOn Z E ↔ IsZero (j.derivedRestrict.obj E) :=
  derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset.trans
    (isZero_derivedRestrict_iff j hj).symm

/-- The objects supported on `Z` are the kernel of the derived restriction along any open immersion
`j` whose image is the complement of `Z`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.derivedSupportedOn_eq_kernel_derivedRestrict
    (j : Y ⟶ X) [IsOpenImmersion j] (hj : j.opensRange = Z.compl) :
    derivedSupportedOn Z = j.derivedRestrict.kernel := by
  ext E
  rw [j.derivedSupportedOn_iff_isZero_derivedRestrict hj, Functor.kernel,
    ObjectProperty.prop_inverseImage_iff]

/-- An object is supported on `Z` if and only if its restriction to the complement of `Z` is zero,
in any model of the derived category of the complement. -/
theorem derivedSupportedOn_iff [HasDerivedCategory.{w'} (Scheme.Opens.toScheme Z.compl).Modules] :
    derivedSupportedOn Z E ↔ IsZero ((Scheme.Opens.ι Z.compl).derivedRestrict.obj E) :=
  Scheme.Hom.derivedSupportedOn_iff_isZero_derivedRestrict _ (Scheme.Opens.opensRange_ι _)

/-- For an open `U`, an object is supported on the complement of `U` if and only if its restriction
to `U` is zero. -/
theorem derivedSupportedOn_compl_iff {U : X.Opens} [HasDerivedCategory.{w'} U.toScheme.Modules] :
    derivedSupportedOn U.compl E ↔ IsZero (U.ι.derivedRestrict.obj E) :=
  U.ι.derivedSupportedOn_iff_isZero_derivedRestrict (by rw [U.opensRange_ι, Opens.compl_compl])

/-- The objects supported on `Z` form a triangulated subcategory of `D(𝒪_X)`. -/
instance : (derivedSupportedOn Z).IsTriangulated :=
  letI := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  inferInstanceAs (Scheme.Opens.ι Z.compl).derivedRestrict.kernel.IsTriangulated

/-- Support on `Z` passes to direct summands. -/
instance : (derivedSupportedOn Z).IsStableUnderRetracts :=
  letI := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  inferInstanceAs (Scheme.Opens.ι Z.compl).derivedRestrict.kernel.IsStableUnderRetracts

/-- Support on a closed subset is monotone in the closed subset. -/
@[gcongr]
theorem derivedSupportedOn_mono (h : Z ≤ W) : derivedSupportedOn Z ≤ derivedSupportedOn W :=
  fun _ hE ↦ derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset.2 fun n ↦
    (derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset.1 hE n).trans h

/-- The objects supported on both `Z` and `W` are those supported on `Z ⊓ W`. -/
theorem derivedSupportedOn_inf (Z W : Closeds X) :
    derivedSupportedOn (Z ⊓ W) = derivedSupportedOn Z ⊓ derivedSupportedOn W := by
  ext E
  simp only [ObjectProperty.prop_inf_iff,
    derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset, Closeds.coe_inf,
    Set.subset_inter_iff, forall_and]

/-- Every object is supported on the whole scheme. -/
@[simp]
theorem derivedSupportedOn_top : derivedSupportedOn (⊤ : Closeds X) = ⊤ := by
  ext E
  simp [derivedSupportedOn_iff_forall_setOf_nontrivial_stalk_homology_subset]

/-- Only zero objects are supported on the empty subset. -/
@[simp]
theorem derivedSupportedOn_bot_iff : derivedSupportedOn ⊥ E ↔ IsZero E := by
  rw [Scheme.Hom.derivedSupportedOn_iff_isZero_derivedRestrict (𝟙 X) (by ext; simp)]
  exact ((Scheme.derivedRestrictId X).app E).isZero_iff

/-- A module placed in one degree is supported on `Z` if and only if its support is contained
in `Z`. -/
@[simp]
theorem derivedSupportedOn_singleFunctor_obj_iff (M : X.Modules) (n : ℤ) :
    derivedSupportedOn Z ((singleFunctor X.Modules n).obj M) ↔
      {x : X | Nontrivial (M.presheaf.stalk x)} ⊆ Z := by
  let := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  exact derivedSupportedOn_iff.trans <|
    (Functor.isZero_mapDerivedCategory_singleFunctor_obj_iff _ M n).trans <|
      isZero_restrict_iff_setOf_nontrivial_stalk_subset M _ (Scheme.Opens.opensRange_ι _)

/-- The structure sheaf, placed in one degree, is supported on `Z` if and only if `Z` is the
whole scheme. -/
@[simp high]
theorem derivedSupportedOn_singleFunctor_unit_iff (n : ℤ) :
    derivedSupportedOn Z ((singleFunctor X.Modules n).obj (𝟙_ X.Modules)) ↔ Z = ⊤ := by
  have hunit : 𝟙_ X.Modules = SheafOfModules.unit X.ringCatSheaf :=
    TauCeti.SheafOfModules.tensorUnit_eq X.sheaf
  have hsupp : {x : X | Nontrivial ((𝟙_ X.Modules).presheaf.stalk x)} = Set.univ := by
    rw [hunit]
    exact Set.eq_univ_of_forall fun x ↦ (unitStalkLinearEquiv x).symm.toEquiv.nontrivial
  rw [derivedSupportedOn_singleFunctor_obj_iff, hsupp, Set.univ_subset_iff, ← Closeds.coe_top,
    SetLike.coe_set_eq]

/-- The derived pullback of an object supported on `Z` is supported on the preimage of `Z`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.derivedSupportedOn_derivedPullback (f : Y ⟶ X)
    (hE : derivedSupportedOn Z E) :
    derivedSupportedOn (Z.preimage f.continuous) (f.derivedPullback.obj E) := by
  let := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ Z.compl).toScheme.Modules
  have hcompl : f ⁻¹ᵁ Z.compl = (Z.preimage f.continuous).compl := by ext; simp
  rw [(f ⁻¹ᵁ Z.compl).ι.derivedSupportedOn_iff_isZero_derivedRestrict
    ((Scheme.Opens.opensRange_ι _).trans hcompl)]
  exact ((f ∣_ Z.compl).derivedPullback.map_isZero (derivedSupportedOn_iff.1 hE)).of_iso
    ((f.restrictDerivedPullbackIso Z.compl).app E)

/-- The restriction along an open immersion of an object supported on `Z` is supported on the
preimage of `Z`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.derivedSupportedOn_derivedRestrict (f : Y ⟶ X)
    [IsOpenImmersion f] (hE : derivedSupportedOn Z E) :
    derivedSupportedOn (Z.preimage f.continuous) (f.derivedRestrict.obj E) :=
  (derivedSupportedOn _).prop_of_iso (f.derivedPullbackIsoDerivedRestrict.app E)
    (f.derivedSupportedOn_derivedPullback hE)

/-- If `E` is supported on `Z`, then so is `E ⊗ᴸ F` for every object `F` of `D(𝒪_X)`. -/
theorem derivedSupportedOn_derivedTensor_left (hE : derivedSupportedOn Z E)
    (F : DerivedCategory X.Modules) :
    derivedSupportedOn Z (((TauCeti.derivedTensor X.Modules).obj E).obj F) :=
  let := HasDerivedCategory.standard (Scheme.Opens.toScheme Z.compl).Modules
  derivedSupportedOn_iff.2 <|
    (((TauCeti.derivedTensor _).flip.obj _).map_isZero (derivedSupportedOn_iff.1 hE)).of_iso
      (((Scheme.Opens.ι Z.compl).derivedRestrictTensorIso.app E).app F).symm

/-- If `F` is supported on `Z`, then so is `E ⊗ᴸ F` for every object `E` of `D(𝒪_X)`. -/
theorem derivedSupportedOn_derivedTensor_right (E : DerivedCategory X.Modules)
    (hF : derivedSupportedOn Z F) :
    derivedSupportedOn Z (((TauCeti.derivedTensor X.Modules).obj E).obj F) :=
  (derivedSupportedOn Z).prop_of_iso (((TauCeti.derivedTensorBraiding X.Modules).app F).app E)
    (derivedSupportedOn_derivedTensor_left hF E)

/-- If `E` is supported on `Z` and `F` on `W`, then the derived tensor product `E ⊗ᴸ F` is supported
on the intersection `Z ⊓ W`. -/
theorem derivedSupportedOn_derivedTensor (hE : derivedSupportedOn Z E)
    (hF : derivedSupportedOn W F) :
    derivedSupportedOn (Z ⊓ W) (((TauCeti.derivedTensor X.Modules).obj E).obj F) := by
  rw [derivedSupportedOn_inf]
  exact ⟨derivedSupportedOn_derivedTensor_left hE F, derivedSupportedOn_derivedTensor_right E hF⟩

/-- In a distinguished triangle `E ⟶ F ⟶ G ⟶ E⟦1⟧`, the cone `G` is supported on `Z` if and only if
`E ⟶ F` is an isomorphism outside `Z`, that is, after restriction along an open immersion `j` whose
image is the complement of `Z`. -/
theorem derivedSupportedOn_obj₃_iff_isIso_derivedRestrict_map_mor₁
    {T : Triangle (DerivedCategory X.Modules)} (hT : T ∈ distTriang _) (j : Y ⟶ X)
    [IsOpenImmersion j] (hj : j.opensRange = Z.compl) :
    derivedSupportedOn Z T.obj₃ ↔ IsIso (j.derivedRestrict.map T.mor₁) :=
  (j.derivedSupportedOn_iff_isZero_derivedRestrict hj).trans <|
    Triangle.isZero₃_iff_isIso₁ _ (j.derivedRestrict.map_distinguished _ hT)

/-- The cone of multiplication by a global function `s` on a module placed in one degree is
supported on the zero locus of `s`, the complement of the basic open `D(s)`. -/
theorem derivedSupportedOn_cone_globalSectionsSmul (M : X.Modules) (s : Γ(X, ⊤)) (n : ℤ)
    {C : DerivedCategory X.Modules} {g : (singleFunctor X.Modules n).obj M ⟶ C}
    {h : C ⟶ ((singleFunctor X.Modules n).obj M)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk ((singleFunctor X.Modules n).map (M.globalSectionsSmul s)) g h ∈
      distTriang _) :
    derivedSupportedOn (X.basicOpen s).compl C := by
  let := HasDerivedCategory.standard (X.basicOpen s).toScheme.Modules
  let j := (X.basicOpen s).ι
  have : IsIso ((restrictFunctor j).map (M.globalSectionsSmul s)) := by
    have := ((pullback j).obj M).isIso_globalSectionsSmul_of_isUnit (X.isUnit_basicOpen_ι_appTop s)
    rw [← pullback_map_globalSectionsSmul] at this
    exact (NatIso.isIso_map_iff (restrictFunctorIsoPullback j) _).2 this
  refine (derivedSupportedOn_obj₃_iff_isIso_derivedRestrict_map_mor₁ hT j
    (by rw [Scheme.Opens.opensRange_ι, Opens.compl_compl])).2 ?_
  refine (NatIso.isIso_map_iff ((restrictFunctor j).mapDerivedCategorySingleFunctor n) _).2 ?_
  rw [Functor.comp_map]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
