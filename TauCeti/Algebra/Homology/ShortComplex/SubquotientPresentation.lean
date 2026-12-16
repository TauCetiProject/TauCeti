/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ImageToKernel
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Exact
public import TauCeti.Algebra.Homology.ShortComplex.Basic
public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.Subobject.Image

/-!
# The homology of a short complex as a subquotient of its middle object

The homology of a short complex `S` in an abelian category is the quotient of the kernel of `S.g`
by the image of `S.f`. This file records it as a subquotient presentation of `S.homology` inside
`S.X₂`, with smaller subobject `imageSubobject S.f` and larger subobject `kernelSubobject S.g`
(`CategoryTheory.ShortComplex.homologyPresentation`). Its projection is the canonical
identification of `kernelSubobject S.g` with the cycles of `S` followed by `S.homologyπ`. A
morphism of short complexes maps these presentations to each other through its middle component,
over the induced morphism in homology (`CategoryTheory.ShortComplex.homologyPresentation_mapsTo`).

For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, the subobjects of `X₂` below the kernel of
`X₂ ⟶ X₃` are the subobjects of `X₁`, and, by the correspondence theorem for the presentation of
`X₃` inside `X₂` with projection `X₂ ⟶ X₃`, those above it are the subobjects of `X₃`. Arguments
about the modular lattice of subobjects of `X₂` use these to pass to the outer terms, for instance
additivity of length and closure of Noetherian objects under extensions.

## Main definitions

* `CategoryTheory.ShortComplex.kernelSubobjectIsoCycles`: the kernel subobject of `S.g` is the
  cycles of `S`.
* `CategoryTheory.ShortComplex.homologyPresentation`: the presentation of `S.homology` inside
  `S.X₂` by `imageSubobject S.f ≤ kernelSubobject S.g`.
* `CategoryTheory.ShortComplex.ShortExact.subobjectIicOrderIso` and
  `CategoryTheory.ShortComplex.ShortExact.subobjectIciOrderIso`: for a short exact sequence `S`,
  the subobjects of `S.X₂` below (above) `kernelSubobject S.g` are the subobjects of `S.X₁`
  (`S.X₃`).

## Main results

* `CategoryTheory.ShortComplex.homologyPresentation_mapsTo`: naturality of the presentation in
  morphisms of short complexes.
* `CategoryTheory.ShortComplex.π_trans_homologyPresentation`: the projection of the presentation
  of the homology inside an object in which `S.X₂` is itself presented.

## References

* [Stacks, Tag 011N](https://stacks.math.columbia.edu/tag/011N)
-/

public section

open CategoryTheory Limits Subobject

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Abelian C] (S : ShortComplex C)

/-- The kernel subobject of `S.g` is the cycles of `S`: both are kernels of `S.g`. -/
noncomputable def kernelSubobjectIsoCycles : (kernelSubobject S.g : C) ≅ S.cycles :=
  kernelSubobjectIso S.g ≪≫ S.cyclesIsoKernel.symm

@[reassoc (attr := simp)]
lemma kernelSubobjectIsoCycles_hom_iCycles :
    S.kernelSubobjectIsoCycles.hom ≫ S.iCycles = (kernelSubobject S.g).arrow := by
  simp [kernelSubobjectIsoCycles]

@[reassoc (attr := simp)]
lemma kernelSubobjectIsoCycles_inv_arrow :
    S.kernelSubobjectIsoCycles.inv ≫ (kernelSubobject S.g).arrow = S.iCycles := by
  simp [kernelSubobjectIsoCycles]

/-- Seen inside the kernel of `S.g`, the image of `S.f` is the kernel of the projection onto the
homology. -/
lemma kernelSubobject_kernelSubobjectIsoCycles_hom_homologyπ :
    kernelSubobject (S.kernelSubobjectIsoCycles.hom ≫ S.homologyπ) =
      (Subobject.pullback (kernelSubobject S.g).arrow).obj (imageSubobject S.f) := by
  -- `S.homologyπ` is a cokernel of `S.toCycles`, so its kernel is the image of `S.toCycles`.
  have hπ : kernelSubobject S.homologyπ = imageSubobject S.toCycles :=
    ((exact_iff_image_eq_kernel (ShortComplex.mk _ _ S.toCycles_comp_homologyπ)).1
      (exact_of_g_is_cokernel _ S.homologyIsCokernel)).symm
  have hf : imageSubobject S.f = (Subobject.map S.iCycles).obj (imageSubobject S.toCycles) := by
    rw [← exists_iso_map, Subobject.exists_obj_imageSubobject, toCycles_i]
  rw [← pullback_kernelSubobject, hπ, hf, ← S.kernelSubobjectIsoCycles_hom_iCycles, pullback_comp,
    pullback_map_self]

/-- The homology of `S` presented inside `S.X₂` as the quotient of the kernel of `S.g` by the
image of `S.f`. Its projection is `S.kernelSubobjectIsoCycles.hom ≫ S.homologyπ`. -/
@[expose] noncomputable def homologyPresentation :
    TauCeti.SubquotientPresentation S.X₂ S.homology :=
  TauCeti.SubquotientPresentation.ofEpi (image_le_kernel _ _ S.zero)
    (S.kernelSubobjectIsoCycles.hom ≫ S.homologyπ)
    S.kernelSubobject_kernelSubobjectIsoCycles_hom_homologyπ

@[simp]
lemma homologyPresentation_B : S.homologyPresentation.B = imageSubobject S.f := (rfl)

@[simp]
lemma homologyPresentation_Z : S.homologyPresentation.Z = kernelSubobject S.g := (rfl)

@[simp]
lemma π_homologyPresentation :
    S.homologyPresentation.π = S.kernelSubobjectIsoCycles.hom ≫ S.homologyπ :=
  TauCeti.SubquotientPresentation.π_ofEpi _ _ _

/-- The projection of the presentation of the homology, as a morphism out of
`kernelSubobject S.g`. -/
lemma π_homologyPresentation' :
    S.homologyPresentation.π = ofLE _ (kernelSubobject S.g) S.homologyPresentation_Z.le ≫
      S.kernelSubobjectIsoCycles.hom ≫ S.homologyπ :=
  TauCeti.SubquotientPresentation.π_ofEpi' _ _ _

/-- A presentation `P` of `S.X₂` inside `A` maps the larger subobject of the presentation of the
homology of `S` inside `A` into the cycles of `S`. -/
@[reassoc (attr := simp)]
lemma ofLE_trans_homologyPresentation_π_g {A : C}
    (P : TauCeti.SubquotientPresentation A S.X₂) :
    ofLE _ _ (P.trans_Z_le S.homologyPresentation) ≫ P.π ≫ S.g = 0 := by
  rw [← Category.assoc, ← kernelSubobject_factors_iff, ← P.factors_preimage_iff, ofLE_arrow]
  exact factors_self _

/-- The projection of the presentation of the homology of `S` inside an object `A`, obtained from a
presentation `P` of `S.X₂` inside `A`: restrict the projection of `P` to the preimage of the
cycles, and take homology classes. -/
lemma π_trans_homologyPresentation {A : C} (P : TauCeti.SubquotientPresentation A S.X₂) :
    (P.trans S.homologyPresentation).π =
      S.liftCycles (ofLE _ _ (P.trans_Z_le S.homologyPresentation) ≫ P.π)
        (by simp) ≫ S.homologyπ := by
  have h : P.preimageπ (kernelSubobject S.g) ≫ S.kernelSubobjectIsoCycles.hom =
      S.liftCycles (ofLE _ _ (P.preimage_le_Z (kernelSubobject S.g)) ≫ P.π)
        (by rw [← P.preimageπ_arrow, Category.assoc, kernelSubobject_arrow_comp, comp_zero]) := by
    simp [← cancel_mono S.iCycles]
  rw [TauCeti.SubquotientPresentation.π_trans, π_homologyPresentation]
  -- The cycles appear as `kernelSubobject S.g` or as `S.homologyPresentation.Z`, which are equal by
  -- definition (`homologyPresentation_Z`).
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.homologyπ) h)

/-- A morphism of short complexes maps the presentation of the homology of its source to that of
its target, through its middle component and over the induced morphism in homology. -/
lemma homologyPresentation_mapsTo {S' : ShortComplex C} (α : S ⟶ S') :
    S.homologyPresentation.MapsTo S'.homologyPresentation α.τ₂ (homologyMap α) := by
  have h : kernelSubobjectMap (Arrow.homMk α.τ₂ α.τ₃ α.comm₂₃) ≫
      S'.kernelSubobjectIsoCycles.hom = S.kernelSubobjectIsoCycles.hom ≫ cyclesMap α := by
    simp [← cancel_mono S'.iCycles]
  refine TauCeti.SubquotientPresentation.mapsTo_iff.2
    ⟨ofLE _ _ S.homologyPresentation_Z.le ≫ kernelSubobjectMap (Arrow.homMk α.τ₂ α.τ₃ α.comm₂₃) ≫
      ofLE _ _ S'.homologyPresentation_Z.ge, by simp, ?_⟩
  rw [π_homologyPresentation', π_homologyPresentation']
  simp [ofLE_comp_ofLE_assoc, reassoc_of% h]

/-- When `S.f = 0` and `S.g = 0`, `S.homologyPresentation` is the identity presentation transported
along `(S.cyclesIsoX₂ hg).symm ≪≫ S.asIsoHomologyπ hf`. -/
lemma homologyPresentation_eq_refl_mapIso (hf : S.f = 0) (hg : S.g = 0) :
    S.homologyPresentation = (TauCeti.SubquotientPresentation.refl S.X₂).mapIso
      ((S.cyclesIsoX₂ hg).symm ≪≫ S.asIsoHomologyπ hf) := by
  refine TauCeti.SubquotientPresentation.ext (by simp [hf]) (by simp [hg]) ?_
  calc S.homologyPresentation.π
      = S.homologyPresentation.Z.arrow ≫ (S.cyclesIsoX₂ hg).inv ≫ S.homologyπ := by
        rw [π_homologyPresentation', ← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ S.homologyπ) ?_
        rw [← cancel_mono S.iCycles]
        simp [cyclesIsoX₂_inv_hom_id]
    _ = _ := by
        rw [TauCeti.SubquotientPresentation.π_mapIso', TauCeti.SubquotientPresentation.π_refl,
          Subobject.ofLE_comp_ofLE_assoc, Subobject.ofLE_arrow_assoc]
        simp [asIsoHomologyπ_hom]

/-- Two short complexes with the same middle object `A`, the same image and the same kernel in it
present their homologies by the same presentation inside `A`, up to an isomorphism `e` of the
homologies that sends the class of a cycle to its class. -/
lemma homologyPresentation_mapIso_eq {A X₁ X₃ X₁' X₃' : C} {f : X₁ ⟶ A} {g : A ⟶ X₃}
    {f' : X₁' ⟶ A} {g' : A ⟶ X₃'} (w : f ≫ g = 0) (w' : f' ≫ g' = 0)
    (e : (ShortComplex.mk f g w).homology ≅ (ShortComplex.mk f' g' w').homology)
    (hB : imageSubobject f = imageSubobject f') (hZ : kernelSubobject g = kernelSubobject g')
    (he : ∀ h : (ShortComplex.mk f g w).iCycles ≫ g' = 0,
      (ShortComplex.mk f g w).homologyπ ≫ e.hom =
        (ShortComplex.mk f' g' w').liftCycles (ShortComplex.mk f g w).iCycles h ≫
          (ShortComplex.mk f' g' w').homologyπ) :
    (ShortComplex.mk f g w).homologyPresentation.mapIso e =
      (ShortComplex.mk f' g' w').homologyPresentation := by
  have h : (ShortComplex.mk f g w).iCycles ≫ g' = 0 := by
    rw [← kernelSubobject_factors_iff, ← hZ, kernelSubobject_factors_iff]
    exact (ShortComplex.mk f g w).iCycles_g
  have hk : (ShortComplex.mk f g w).kernelSubobjectIsoCycles.hom ≫
      (ShortComplex.mk f' g' w').liftCycles (ShortComplex.mk f g w).iCycles h =
        ofLE _ _ hZ.le ≫ (ShortComplex.mk f' g' w').kernelSubobjectIsoCycles.hom := by
    simp [← cancel_mono (ShortComplex.mk f' g' w').iCycles]
  refine TauCeti.SubquotientPresentation.ext hB hZ ?_
  rw [TauCeti.SubquotientPresentation.π_mapIso, π_homologyPresentation, π_homologyPresentation]
  -- The cycles appear as `kernelSubobject _` or as `(homologyPresentation _).Z`, which are equal by
  -- definition (`homologyPresentation_Z`).
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (he h)).trans ((reassoc_of% hk) (homologyπ _)))

/-- Naturality of `homologyPresentation`: the induced map is `ShortComplex.homologyMap φ`. -/
lemma mapInduced_homologyPresentation {S S' : ShortComplex C} (φ : S ⟶ S') :
    S.homologyPresentation.mapInduced S'.homologyPresentation φ.τ₂
        (exists_kernelSubobject_le φ) (exists_imageSubobject_le φ) =
      ShortComplex.homologyMap φ :=
  (S.homologyPresentation_mapsTo φ).mapInduced_eq _ _

namespace ShortExact

variable {S : ShortComplex C} (hS : S.ShortExact)
include hS

/-- For a short exact sequence `S`, the subobjects of `S.X₂` below the kernel of `S.g` are the
subobjects of `S.X₁`: by exactness that kernel is the subobject represented by `S.f`. -/
noncomputable def subobjectIicOrderIso : Set.Iic (kernelSubobject S.g) ≃o Subobject S.X₁ :=
  haveI := hS.mono_f
  (subobjectOrderIso _).symm.trans <| mapIsoToOrderIso <| isoOfEqMk _ S.f <| by
    rw [← imageSubobject_mono]
    exact (S.exact_iff_image_eq_kernel.1 hS.exact).symm

/-- For a short exact sequence `S`, the subobjects of `S.X₂` above the kernel of `S.g` are the
subobjects of `S.X₃`. This is the correspondence theorem for the presentation of `S.X₃` inside
`S.X₂` by `kernelSubobject S.g ≤ ⊤` with projection `S.g`. -/
noncomputable def subobjectIciOrderIso : Set.Ici (kernelSubobject S.g) ≃o Subobject S.X₃ :=
  haveI := hS.epi_g
  (Set.orderIsoOfEq _ _ (by
    rw [TauCeti.SubquotientPresentation.ofEpi_B, TauCeti.SubquotientPresentation.ofEpi_Z,
      Set.Icc_top])).trans
    (TauCeti.SubquotientPresentation.ofEpi (le_top : kernelSubobject S.g ≤ ⊤)
      ((⊤ : Subobject S.X₂).arrow ≫ S.g)
      (by rw [← pullback_bot, pullback_comp, pullback_bot])).orderIso.symm

/-- A subobject `T` of `S.X₁` corresponds to its image `(Subobject.map S.f).obj T` in `S.X₂`. -/
@[simp]
lemma coe_subobjectIicOrderIso_symm_apply (T : Subobject S.X₁) :
    (hS.subobjectIicOrderIso.symm T : Subobject S.X₂) =
      haveI := hS.mono_f
      (Subobject.map S.f).obj T := by
  have := hS.mono_f
  rw [subobjectIicOrderIso, OrderIso.symm_trans_apply, OrderIso.symm_symm]
  -- Unfold `subobjectOrderIso` and the inverse of `mapIsoToOrderIso`, which are images under
  -- `(kernelSubobject S.g).arrow` and under the inverse of the isomorphism onto `S.X₁`.
  change Subobject.mk (_ ≫ _) = _
  rw [← Subobject.map_mk, mk_arrow]
  change (Subobject.map _).obj ((Subobject.map _).obj T) = _
  rw [← Subobject.map_comp]
  simp only [isoOfEqMk_inv, ofMkLE_arrow]

/-- A subobject `T` of `S.X₂` below the kernel of `S.g` corresponds to its pullback along `S.f`. -/
@[simp]
lemma subobjectIicOrderIso_apply (T : Set.Iic (kernelSubobject S.g)) :
    hS.subobjectIicOrderIso T = (Subobject.pullback S.f).obj T := by
  have := hS.mono_f
  conv_rhs => rw [← hS.subobjectIicOrderIso.symm_apply_apply T,
    coe_subobjectIicOrderIso_symm_apply, pullback_map_self]

/-- A subobject `T` of `S.X₃` corresponds to its pullback `(Subobject.pullback S.g).obj T` in
`S.X₂`. -/
@[simp]
lemma coe_subobjectIciOrderIso_symm_apply (T : Subobject S.X₃) :
    (hS.subobjectIciOrderIso.symm T : Subobject S.X₂) = (Subobject.pullback S.g).obj T := by
  have := hS.epi_g
  rw [subobjectIciOrderIso, OrderIso.symm_trans_apply, OrderIso.symm_symm]
  -- `Set.orderIsoOfEq` does not change the underlying subobject.
  change ((TauCeti.SubquotientPresentation.ofEpi (le_top : kernelSubobject S.g ≤ ⊤)
    ((⊤ : Subobject S.X₂).arrow ≫ S.g) _).orderIso T).val = _
  rw [TauCeti.SubquotientPresentation.coe_orderIso_apply,
    ← map_pullback_arrow_of_le (TauCeti.SubquotientPresentation.preimage_le_Z _ T),
    TauCeti.SubquotientPresentation.pullback_Z_arrow_preimage,
    TauCeti.SubquotientPresentation.π_ofEpi', pullback_comp, pullback_comp, ← pullback_comp,
    ofLE_arrow]
  exact map_pullback_arrow_of_le le_top

/-- A subobject `T` of `S.X₂` above the kernel of `S.g` corresponds to its image along `S.g`. -/
@[simp]
lemma subobjectIciOrderIso_apply (T : Set.Ici (kernelSubobject S.g)) :
    hS.subobjectIciOrderIso T = («exists» S.g).obj T := by
  have := hS.epi_g
  conv_rhs => rw [← hS.subobjectIciOrderIso.symm_apply_apply T,
    coe_subobjectIciOrderIso_symm_apply, exists_pullback_eq_self_of_epi]

end ShortExact

end CategoryTheory.ShortComplex
