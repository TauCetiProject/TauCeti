/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Tilde.DerivedTensor

/-!
# Derived tensor products preserve quasi-coherent cohomology

The unbounded derived tensor product of two objects of `D_QCoh(𝒪_X)` again has quasi-coherent
cohomology (`TauCeti.AlgebraicGeometry.Coherent.derivedTensor_mem_DQCoh`). There are no boundedness,
quasi-compactness or separation hypotheses on the scheme or the complexes.

On an affine scheme the assertion follows from the equivalence with the derived category of
modules and its tensor comparison `TauCeti.AlgebraicGeometry.tildeDerivedTensorIso`. On a general
scheme, `Scheme.Hom.derivedRestrictTensorIso` identifies the restriction of the tensor product
with the tensor product of the restrictions, so the affine assertion applies on an affine cover.

## References

* [Stacks Project, Lemma 36.3.9, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe w u

namespace TauCeti.AlgebraicGeometry.Coherent

/-- On an affine spectrum, the derived tensor product preserves quasi-coherent cohomology. -/
private theorem derivedTensor_mem_DQCoh_spec (A : CommRingCat.{u})
    [HasDerivedCategory.{w} (Spec A).Modules] {K L : DerivedCategory (Spec A).Modules}
    (hK : DQCoh (Spec A) K) (hL : DQCoh (Spec A) L) :
    DQCoh (Spec A) (((derivedTensor (Spec A).Modules).obj K).obj L) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  obtain ⟨M, ⟨e⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff K).2 hK
  obtain ⟨N, ⟨e'⟩⟩ := (DQCoh.mem_essImage_mapDerivedCategory_tildeFunctor_iff L).2 hL
  have h := (DQCoh (Spec A)).prop_of_iso
    (((tildeDerivedTensorIso A).app M).app N).symm
    (DQCoh.mapDerivedCategory_tildeFunctor_obj A (((derivedTensor _).obj M).obj N))
  exact (DQCoh (Spec A)).prop_of_iso
    ((((derivedTensor _).mapIso e).app _) ≪≫ ((derivedTensor _).obj K).mapIso e') h

/-- The unbounded derived tensor product of two complexes with quasi-coherent cohomology has
quasi-coherent cohomology, on any scheme. -/
theorem derivedTensor_mem_DQCoh {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules} (hK : DQCoh X K) (hL : DQCoh X L) :
    DQCoh X (((derivedTensor X.Modules).obj K).obj L) := by
  let (U : X.affineOpens) := HasDerivedCategory.standard U.val.toScheme.Modules
  refine (DQCoh.mem_iff_of_iSup_eq_top (fun U : X.affineOpens ↦ U.val)
    (iSup_affineOpens_eq_top X) _).2 fun U ↦ ?_
  let e := U.val.toScheme.isoSpec
  let := HasDerivedCategory.standard (Spec Γ(U.val.toScheme, ⊤)).Modules
  let K' := U.val.ι.derivedRestrict.obj K
  let L' := U.val.ι.derivedRestrict.obj L
  have h := derivedTensor_mem_DQCoh_spec Γ(U.val.toScheme, ⊤)
    (DQCoh.restrict e.inv (DQCoh.restrict U.val.ι hK))
    (DQCoh.restrict e.inv (DQCoh.restrict U.val.ι hL))
  have ht := (DQCoh (Spec Γ(U.val.toScheme, ⊤))).prop_of_iso
    (((e.inv.derivedRestrictTensorIso).app K').app L') h
  have hU := (DQCoh U.val.toScheme).prop_of_iso
    ((e.hom.derivedRestrictComp e.inv (𝟙 _) e.hom_inv_id).app _ ≪≫
      (Scheme.derivedRestrictId U.val.toScheme).app _) (DQCoh.restrict e.hom ht)
  exact (DQCoh U.val.toScheme).prop_of_iso
    (((U.val.ι.derivedRestrictTensorIso).app K).app L) hU

end TauCeti.AlgebraicGeometry.Coherent
