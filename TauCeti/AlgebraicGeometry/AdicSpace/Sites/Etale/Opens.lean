/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Limits
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.OpenMap
public import TauCeti.AlgebraicGeometry.AdicSpace.Sites.Etale.Basic
import TauCeti.Data.Set.Image

/-!
# Open subspaces as étale adic spaces

For an analytic adic space `X`, the inclusion `opensToSmallEtale` of open subspaces into
the category of ordinary adic spaces étale over `X` is continuous, fully faithful and preserves
limits. Its left adjoint sends an étale space to its open image. The image detects joint
surjectivity of families with open target, relating covers in the analytic topology to families
in the étale category.

For the local description of étale morphisms, see Kedlaya and Liu, *Relative p-adic Hodge
theory: foundations*, §8.2, Definition 8.2.16. For locally strongly sheafy `X`, the target
describes the étale site discussed after Definition 8.2.19.

The image adjunction adapts the scheme proof
`AlgebraicGeometry.Scheme.etaleToOpensAdjunction` in
[Tau Ceti's scheme comparison](https://github.com/TauCetiProject/TauCeti/blob/735efb9ba5457d29a01b4d6bbb1be679095c6c41/TauCeti/AlgebraicGeometry/Sites/Etale/Opens.lean).
-/

public section

open CategoryTheory TopologicalSpace

namespace TauCeti.AdicSpace

universe u

variable {X : AdicSpace.{u}} (hX : X.IsAnalytic)

/-- The open subspace on `U` as an étale space over `X`. The underlying space and arrow
are exposed so maps to restrictions can be used directly as maps over `X`. -/
@[simps! obj_left obj_hom, simps! -isSimp map_left]
noncomputable abbrev opensToSmallEtale : Opens X.obj ⥤ smallEtale X where
  obj U := MorphismProperty.Over.mk ⊤ (X.ofRestrict U)
    (IsEtaleLocalDescription.of_isOpenImmersion _ hX)
  map {U V} i := MorphismProperty.Over.homMk
    (liftOfIsOpenImmersion (X.ofRestrict V) (X.ofRestrict U)
      (by rw [range_ofRestrict, range_ofRestrict]; exact i.le))
    (liftOfIsOpenImmersion_fac _ _ _)
  map_id U := MorphismProperty.Over.Hom.ext <| (cancel_mono (X.ofRestrict U)).mp
    (by simp)
  map_comp {U V W} i j := MorphismProperty.Over.Hom.ext <| (cancel_mono (X.ofRestrict W)).mp
    (by simp)

variable (X) in
/-- The open image of an étale adic space over `X`. -/
noncomputable def smallEtaleToOpens : smallEtale X ⥤ Opens X.obj where
  obj V := ⟨Set.range V.hom.hom.base, V.prop.isOpenMap.isOpen_range⟩
  map {V W} φ := homOfLE <| by
    simp only [← SetLike.coe_subset_coe, Opens.coe_mk]
    rw [← MorphismProperty.Over.w φ, comp_hom_base]
    exact Set.range_comp_subset_range _ _

@[simp]
theorem coe_smallEtaleToOpens_obj (V : smallEtale X) :
    ((smallEtaleToOpens X).obj V : Set X.obj) = Set.range V.hom.hom.base :=
  (rfl)

@[simp]
theorem mem_smallEtaleToOpens_obj (V : smallEtale X) (x : X.obj) :
    x ∈ (smallEtaleToOpens X).obj V ↔ ∃ y : V.left.obj, V.hom.hom.base y = x :=
  (Set.ext_iff.mp (coe_smallEtaleToOpens_obj V) x).trans Set.mem_range

@[simp]
theorem smallEtaleToOpens_obj_opensToSmallEtale_obj (U : Opens X.obj) :
    (smallEtaleToOpens X).obj ((opensToSmallEtale hX).obj U) = U :=
  SetLike.coe_injective <| (coe_smallEtaleToOpens_obj _).trans (X.range_ofRestrict U)

/-- Maps over the base into an open subspace are unique. -/
instance subsingleton_hom_opensToSmallEtale_obj (V : smallEtale X) (U : Opens X.obj) :
    Subsingleton (V ⟶ (opensToSmallEtale hX).obj U) :=
  ⟨fun φ ψ ↦ MorphismProperty.Over.Hom.ext <| (cancel_mono (X.ofRestrict U)).mp <|
    (MorphismProperty.Over.w φ).trans (MorphismProperty.Over.w ψ).symm⟩

/-- The image is left adjoint to the inclusion of opens. A map over `X` into `U` exists
precisely when the image lies in `U`. -/
noncomputable def smallEtaleToOpensAdjunction : smallEtaleToOpens X ⊣ opensToSmallEtale hX :=
  Adjunction.mkOfHomEquiv
    { homEquiv (V : smallEtale X) (U : Opens X.obj) :=
        equivOfSubsingletonOfSubsingleton
          (fun i ↦ MorphismProperty.Over.homMk
            -- Fix the target before elaborating the lift, as the functor hides the restriction.
            (show V.left ⟶ X.restrict U from liftOfIsOpenImmersion (X.ofRestrict U) V.hom (by
              rw [range_ofRestrict, ← coe_smallEtaleToOpens_obj V]
              exact i.le)) (liftOfIsOpenImmersion_fac (X.ofRestrict U) V.hom _))
          (fun φ ↦ homOfLE <| by
            rw [← smallEtaleToOpens_obj_opensToSmallEtale_obj hX U]
            exact ((smallEtaleToOpens X).map φ).le)
      homEquiv_naturality_left_symm _ _ := Subsingleton.elim _ _
      homEquiv_naturality_right _ _ := Subsingleton.elim _ _ }

instance : (opensToSmallEtale hX).IsRightAdjoint :=
  (smallEtaleToOpensAdjunction hX).isRightAdjoint

instance : IsIso (smallEtaleToOpensAdjunction hX).counit :=
  have (U : Opens X.obj) : IsIso ((smallEtaleToOpensAdjunction hX).counit.app U) :=
    homOfLE_isIso_of_eq _ (smallEtaleToOpens_obj_opensToSmallEtale_obj hX U)
  NatIso.isIso_of_isIso_app _

/-- The inclusion of analytic opens into étale spaces is fully faithful. -/
noncomputable def fullyFaithfulOpensToSmallEtale : (opensToSmallEtale hX).FullyFaithful :=
  (smallEtaleToOpensAdjunction hX).fullyFaithfulROfIsIsoCounit

instance : (opensToSmallEtale hX).Full :=
  (fullyFaithfulOpensToSmallEtale hX).full

/-- For maps to an open subspace, membership in the image can be checked in the base. -/
theorem mem_range_left_iff_mem_smallEtaleToOpens_obj {V : smallEtale X} {U : Opens X.obj}
    (φ : V ⟶ (opensToSmallEtale hX).obj U) (x : (X.restrict U).obj) :
    x ∈ Set.range φ.left.hom.base ↔ x.val ∈ (smallEtaleToOpens X).obj V := by
  -- Expose the restriction codomain hidden by the inclusion functor.
  let l : V.left ⟶ X.restrict U := φ.left
  have hw : l ≫ X.ofRestrict U = V.hom := MorphismProperty.Over.w φ
  rw [← SetLike.mem_coe, coe_smallEtaleToOpens_obj, ← hw, comp_hom_base,
    ← X.ofRestrict_base_apply U x]
  exact Set.ext_iff.mp
    ((X.ofRestrict U).hom.isOpenEmbedding.injective.preimage_range_comp l.hom.base).symm x

/-- Joint surjectivity of an arbitrary étale family over an open subspace amounts to the
images of its domains covering that open in the base. -/
theorem mem_smallEtalePrecoverage_opensToSmallEtale_iff {U : Opens X.obj}
    {R : Presieve ((opensToSmallEtale hX).obj U)} :
    R ∈ X.smallEtalePrecoverage _ ↔
      ∀ x ∈ U, ∃ (V : smallEtale X) (φ : V ⟶ (opensToSmallEtale hX).obj U),
        R φ ∧ x ∈ (smallEtaleToOpens X).obj V := by
  rw [mem_smallEtalePrecoverage_iff]
  constructor
  · intro h x hx
    obtain ⟨V, φ, hφ, hmem⟩ := h ⟨x, hx⟩
    exact ⟨V, φ, hφ, (mem_range_left_iff_mem_smallEtaleToOpens_obj hX φ _).mp hmem⟩
  · intro h x
    obtain ⟨V, φ, hφ, hmem⟩ := h x.val x.property
    exact ⟨V, φ, hφ, (mem_range_left_iff_mem_smallEtaleToOpens_obj hX φ x).mpr hmem⟩

/-- The generating étale covers restrict on opens to the usual open covers. -/
theorem map_opensToSmallEtale_mem_smallEtalePrecoverage_iff {U : Opens X.obj}
    {R : Presieve U} :
    R.map (opensToSmallEtale hX) ∈ X.smallEtalePrecoverage _ ↔
      ∀ x ∈ U, ∃ (V : Opens X.obj) (i : V ⟶ U), R i ∧ x ∈ V := by
  rw [mem_smallEtalePrecoverage_opensToSmallEtale_iff]
  constructor
  · intro h x hx
    obtain ⟨_, _, ⟨hi⟩, hmem⟩ := h x hx
    rw [smallEtaleToOpens_obj_opensToSmallEtale_obj] at hmem
    exact ⟨_, _, hi, hmem⟩
  · intro h x hx
    obtain ⟨V, i, hi, hmem⟩ := h x hx
    exact ⟨_, _, ⟨hi⟩, by rw [smallEtaleToOpens_obj_opensToSmallEtale_obj]; exact hmem⟩

/-- Restricting étale sheaves along the open subspace functor gives analytic sheaves. -/
instance : (opensToSmallEtale hX).IsContinuous
    (Opens.grothendieckTopology X.obj) X.smallEtaleTopology := by
  rw [Functor.isContinuous_iff_coverPreserving, smallEtaleTopology_def]
  constructor
  intro U S hS
  have h := (map_opensToSmallEtale_mem_smallEtalePrecoverage_iff hX (R := S.arrows)).mpr
    ((Opens.mem_grothendieckTopology X.obj).mp hS)
  simpa only [Sieve.generate_map_eq_functorPushforward, Sieve.generate_sieve] using
    X.smallEtalePrecoverage.generate_mem_toGrothendieck h

end TauCeti.AdicSpace
