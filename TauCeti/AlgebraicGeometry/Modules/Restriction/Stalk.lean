/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Stalks of the restriction of a module along an open immersion

Let `f : X ⟶ Y` be an open immersion and `M` a sheaf of modules on `Y`. The stalk of the
restriction `M|_X` at a point `x` is the stalk of `M` at `f x`, through Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso`. This file records that this additive
isomorphism is semilinear along the stalk map `f.stalkMap x : 𝒪_{Y, f x} ⟶ 𝒪_{X, x}`, which is an
isomorphism of local rings.

This is what transports a flatness hypothesis on a sheaf to its restrictions over the members of
an affine open cover, where the affine cohomology and base change theorems apply.

## Main results

* `AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv`: the stalk of `M|_X` at `x` is the
  stalk of `M` at `f x`;
* `AlgebraicGeometry.Scheme.Modules.restrictStalkAddEquiv_stalkMap_smul`: this identification is
  semilinear along `f.stalkMap x`.
* `AlgebraicGeometry.Scheme.Modules.restrictStalkLinearEquiv`: the linear form of this
  identification, with scalars on the target restricted along the inverse stalk map.
* `AlgebraicGeometry.Scheme.Modules.nontrivial_stalk_iff_of_restrict_iso`: modules with
  isomorphic restrictions along `f` have nontrivial stalks at the same points of its image.
* `AlgebraicGeometry.Scheme.Modules.isZero_restrict_iff_forall_subsingleton_stalk`: the restriction
  `M|_X` is zero if and only if the stalks of `M` vanish at the points of the image of `f`.
* `AlgebraicGeometry.Scheme.Modules.isZero_restrict_iff_setOf_nontrivial_stalk_subset`: if the image
  of `f` is the complement of `Z`, this says that the support of `M` is contained in `Z`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) (x : X)

/-- The stalk at `x` of the restriction of `M` along an open immersion `f` is the stalk of `M` at
`f x`, as an additive group. -/
def restrictStalkAddEquiv :
    (M.restrict f).presheaf.stalk x ≃+ M.presheaf.stalk (f x) :=
  ((restrictStalkNatIso f x).app M).addCommGroupIsoToAddEquiv

/-- The identification of the stalks of the restriction sends the germ of a section over `U` to
the germ of the same section over `f ''ᵁ U`. -/
@[simp]
lemma restrictStalkAddEquiv_germ (U : X.Opens) (hx : x ∈ U) (m : Γ(M.restrict f, U)) :
    restrictStalkAddEquiv f M x ((M.restrict f).presheaf.germ U x hx m) =
      M.presheaf.germ (f ''ᵁ U) (f x) (by simpa using hx) ((M.restrictAppIso f U).hom m) :=
  ConcreteCategory.congr_hom (germ_restrictStalkNatIso_hom_app f x M hx) m

/-- **The identification of stalks is semilinear.** For `r` in the local ring of `Y` at `f x`,
the stalk identification of the restriction of `M` along an open immersion `f` sends the action
of `f.stalkMap x r` to the action of `r`. -/
theorem restrictStalkAddEquiv_stalkMap_smul (r : Y.presheaf.stalk (f x))
    (m : (M.restrict f).presheaf.stalk x) :
    restrictStalkAddEquiv f M x (f.stalkMap x r • m) = r • restrictStalkAddEquiv f M x m := by
  obtain ⟨U, hxU, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq Y.presheaf r
  obtain ⟨W, hxW, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq (M.restrict f).presheaf m
  -- Represent both germs over the common open `W' = W ⊓ f⁻¹ U`.
  let W' : X.Opens := W ⊓ f ⁻¹ᵁ U
  have hxW' : x ∈ W' := ⟨hxW, hxU⟩
  have hW'W : W' ≤ W := inf_le_left
  have hW'U : W' ≤ f ⁻¹ᵁ U := inf_le_right
  set r' : Γ(X, W') := f.appLE U W' hW'U r
  set m' : Γ(M.restrict f, W') := (M.restrict f).presheaf.map (homOfLE hW'W).op m
  have hr : f.stalkMap x (Y.presheaf.germ U (f x) hxU r) = X.presheaf.germ W' x hxW' r' := by
    rw [Scheme.Hom.germ_stalkMap_apply]
    simp only [r', Scheme.Hom.appLE]
    exact (X.presheaf.germ_res_apply (homOfLE hW'U) x hxW' _).symm
  have hm : (M.restrict f).presheaf.germ W x hxW m = (M.restrict f).presheaf.germ W' x hxW' m' :=
    ((M.restrict f).presheaf.germ_res_apply (homOfLE hW'W) x hxW' m).symm
  -- The section `r'` of `𝒪_X` over `W'` corresponds to the restriction of `r` to `f ''ᵁ W'`.
  have hr' : Y.presheaf.germ (f ''ᵁ W') (f x) (by simpa using hxW') ((f.appIso W').inv r') =
      Y.presheaf.germ U (f x) hxU r := by
    simp only [r']
    rw [Scheme.Hom.appLE_appIso_inv_apply]
    exact Y.presheaf.germ_res_apply _ (f x) _ r
  rw [hr, hm, ← germ_smul, restrictStalkAddEquiv_germ, restrictStalkAddEquiv_germ,
    smul_restrictAppIso_hom_apply, germ_smul, hr']

/-- The stalk of a restricted module is linearly equivalent to the original stalk with
scalars restricted along the inverse of the open-immersion stalk map. -/
def restrictStalkLinearEquiv :
    letI : Module (X.presheaf.stalk x) (M.presheaf.stalk (f x)) :=
      Module.compHom _ (inv (f.stalkMap x)).hom
    (M.restrict f).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] M.presheaf.stalk (f x) := by
  let : Module (X.presheaf.stalk x) (M.presheaf.stalk (f x)) :=
    Module.compHom _ (inv (f.stalkMap x)).hom
  refine (restrictStalkAddEquiv f M x).toLinearEquiv fun r m ↦ ?_
  have h := restrictStalkAddEquiv_stalkMap_smul f M x (inv (f.stalkMap x) r) m
  rw [IsIso.inv_hom_id_apply] at h
  -- The target scalar action is the restriction of scalars along the inverse stalk map.
  exact h

/-- The stalk linear equivalence acts by the canonical restriction isomorphism. -/
@[simp]
theorem restrictStalkLinearEquiv_apply (m : (M.restrict f).presheaf.stalk x) :
    restrictStalkLinearEquiv f M x m = ((restrictStalkNatIso f x).app M).hom m := by
  let : Module (X.presheaf.stalk x) (M.presheaf.stalk (f x)) :=
    Module.compHom _ (inv (f.stalkMap x)).hom
  unfold restrictStalkLinearEquiv restrictStalkAddEquiv
  exact (congrFun (AddEquiv.coe_toLinearEquiv _ _) m).trans
    (Iso.addCommGroupIsoToAddEquiv_apply _ _)

/-- The inverse stalk linear equivalence acts by the inverse restriction isomorphism. -/
@[simp]
theorem restrictStalkLinearEquiv_symm_apply (m : M.presheaf.stalk (f x)) :
    (restrictStalkLinearEquiv f M x).symm m = ((restrictStalkNatIso f x).app M).inv m := by
  let : Module (X.presheaf.stalk x) (M.presheaf.stalk (f x)) :=
    Module.compHom _ (inv (f.stalkMap x)).hom
  unfold restrictStalkLinearEquiv restrictStalkAddEquiv
  exact (congrFun (AddEquiv.coe_toLinearEquiv_symm _ _) m).trans
    (Iso.addCommGroupIsoToAddEquiv_symm_apply _ _)

variable {M} in
/-- Two modules whose restrictions along an open immersion `f` are isomorphic have nontrivial
stalks at the same points of the image of `f`. -/
theorem nontrivial_stalk_iff_of_restrict_iso {N : Y.Modules} (e : M.restrict f ≅ N.restrict f) :
    Nontrivial (M.presheaf.stalk (f x)) ↔ Nontrivial (N.presheaf.stalk (f x)) :=
  ((restrictStalkAddEquiv f M x).symm.trans <|
    ((stalkFunctor x).mapIso e).addCommGroupIsoToAddEquiv.trans
      (restrictStalkAddEquiv f N x)).toEquiv.nontrivial_congr

/-- The restriction of a module along an open immersion `f` is zero if and only if the stalks of the
module vanish at the points of the image of `f`. -/
theorem isZero_restrict_iff_forall_subsingleton_stalk (M : Y.Modules) (f : X ⟶ Y)
    [IsOpenImmersion f] :
    IsZero (M.restrict f) ↔ ∀ x : X, Subsingleton (M.presheaf.stalk (f x)) :=
  (isZero_iff_forall_subsingleton_stalk _).trans <|
    forall_congr' fun x ↦ (restrictStalkAddEquiv f M x).toEquiv.subsingleton_congr

/-- The restriction of a module along an open immersion `f` whose image is the complement of `Z` is
zero if and only if the support of the module is contained in `Z`. -/
theorem isZero_restrict_iff_setOf_nontrivial_stalk_subset (M : Y.Modules) (f : X ⟶ Y)
    [IsOpenImmersion f] {Z : TopologicalSpace.Closeds Y} (hf : f.opensRange = Z.compl) :
    IsZero (M.restrict f) ↔ {y : Y | Nontrivial (M.presheaf.stalk y)} ⊆ Z := by
  have hmem (y : Y) : y ∉ Z ↔ ∃ x, f x = y := by
    rw [← Scheme.Hom.mem_opensRange, hf, ← SetLike.mem_coe (p := Z.compl),
      TopologicalSpace.Closeds.coe_compl, Set.mem_compl_iff, SetLike.mem_coe]
  simp only [isZero_restrict_iff_forall_subsingleton_stalk, setOf_nontrivial_stalk_subset_iff,
    SetLike.mem_coe, hmem, forall_exists_index, forall_apply_eq_imp_iff]

end AlgebraicGeometry.Scheme.Modules
