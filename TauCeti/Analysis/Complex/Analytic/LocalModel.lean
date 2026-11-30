/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicSheaf
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The complex line as a holomorphic local model

`holomorphicStructureSheafOne` puts the pointwise ring structure on the sections of
`holomorphicSheaf ℂ`. It is identified with the complex-manifold structure sheaf
`holomorphicStructureSheaf 𝓘(ℂ) ℂ` by `holomorphicStructureSheafOneIso`, which leaves
section values unchanged. Forgetting the rings gives the pinned sheaf of types itself,
by `holomorphicStructureSheaf_one_carrier_eq_holomorphicSheaf`.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

/-- On an open subset of `ℂ`, the pinned holomorphy predicate agrees with manifold
analyticity for the identity model. -/
theorem isHolomorphicSection_iff_contMDiff {U : Opens (TopCat.of ℂ)} {f : U → ℂ} :
    IsHolomorphicSection f ↔ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  rw [isHolomorphicSection_iff]
  constructor
  · rintro ⟨g, hg, hfg⟩
    have h : ContDiffOn ℂ ω g (U : Set ℂ) := hg.contDiffOn U.isOpen.uniqueDiffOn
    have hf : f = g ∘ Subtype.val := funext hfg
    rw [hf]
    exact h.contMDiff_comp_subtypeVal
  · intro hf
    let g : ℂ → ℂ := Subtype.val.extend f 0
    have hg : DifferentiableOn ℂ g (U : Set ℂ) := by
      intro z hz
      have h : ContDiffAt ℂ ω g z := contMDiffAt_iff_contDiffAt.1
        ((hf ⟨z, hz⟩).extend_subtypeVal 0)
      exact (h.differentiableAt (by simp)).differentiableWithinAt
    exact ⟨g, (Complex.analyticOnNhd_iff_differentiableOn U.isOpen).2 hg,
      fun x ↦ (Subtype.val_injective.extend_apply f 0 x).symm⟩

/-- The subring of functions on an open subset `U` of `ℂ` satisfying
`TauCeti.IsHolomorphicSection`. -/
def _root_.TopologicalSpace.Opens.holomorphicSectionSubring (U : Opens (TopCat.of ℂ)) :
    Subring (U → ℂ) where
  carrier := {f | IsHolomorphicSection f}
  zero_mem' := isHolomorphicSection_iff_contMDiff.2 contMDiff_const
  one_mem' := isHolomorphicSection_iff_contMDiff.2 contMDiff_const
  add_mem' hf hg := isHolomorphicSection_iff_contMDiff.2
    ((isHolomorphicSection_iff_contMDiff.1 hf).add (isHolomorphicSection_iff_contMDiff.1 hg))
  mul_mem' hf hg := isHolomorphicSection_iff_contMDiff.2
    ((isHolomorphicSection_iff_contMDiff.1 hf).mul (isHolomorphicSection_iff_contMDiff.1 hg))
  neg_mem' hf := isHolomorphicSection_iff_contMDiff.2 (isHolomorphicSection_iff_contMDiff.1 hf).neg

/-- Membership in `Opens.holomorphicSectionSubring` is the pinned holomorphy predicate. -/
@[simp]
theorem _root_.TopologicalSpace.Opens.mem_holomorphicSectionSubring_iff
    {U : Opens (TopCat.of ℂ)} {f : U → ℂ} :
    f ∈ U.holomorphicSectionSubring ↔ IsHolomorphicSection f := Iff.rfl

/-- The holomorphic structure sheaf on `ℂ`, with the sections of the pinned
`holomorphicSheaf ℂ` as its carriers and pointwise ring operations. -/
def holomorphicStructureSheafOne : TopCat.Sheaf CommRingCat (TopCat.of ℂ) where
  obj :=
    { obj := fun U ↦ CommRingCat.of (unop U).holomorphicSectionSubring
      map i := CommRingCat.ofHom <|
        (RingHom.pi fun x ↦ Pi.evalRingHom (fun _ ↦ ℂ)
          (Opens.inclusion (leOfHom i.unop) x)).restrict
          _ _ (fun _ hf ↦ IsHolomorphicSection.mono (leOfHom i.unop) hf)
      map_id _ := rfl
      map_comp _ _ := rfl }
  property := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).2 <|
    have h : (holomorphicPresheaf ℂ).IsSheaf :=
      holomorphicSheaf_obj (E := ℂ) ▸ (holomorphicSheaf ℂ).property
    h

/-- Forgetting the rings in the presheaf of `holomorphicStructureSheafOne` recovers
the pinned restriction functor `holomorphicPresheaf ℂ`. -/
@[simp]
theorem holomorphicStructureSheafOne_comp_forget :
    holomorphicStructureSheafOne.obj ⋙ forget CommRingCat = holomorphicPresheaf ℂ := by rfl

/-- Forgetting the rings of `holomorphicStructureSheafOne` recovers
`holomorphicSheaf ℂ`, including all restriction maps. -/
@[simp]
theorem holomorphicStructureSheaf_one_carrier_eq_holomorphicSheaf :
    (sheafCompose (Opens.grothendieckTopology (TopCat.of ℂ)) (forget CommRingCat)).obj
      holomorphicStructureSheafOne = holomorphicSheaf ℂ := by
  exact ObjectProperty.FullSubcategory.ext
    (holomorphicStructureSheafOne_comp_forget.trans holomorphicSheaf_obj.symm)

namespace holomorphicStructureSheafOne

/-- Evaluation of a section of `holomorphicStructureSheafOne` at a point of its domain. -/
def eval {U : (Opens (TopCat.of ℂ))ᵒᵖ} (x : ↥(unop U)) :
    holomorphicStructureSheafOne.obj.obj U →+* ℂ :=
  (Pi.evalRingHom (fun _ ↦ ℂ) x).comp (unop U).holomorphicSectionSubring.subtype

/-- Evaluating a restricted section of `holomorphicStructureSheafOne` is evaluating the
original section at the same point. -/
@[simp]
theorem eval_map {U V : (Opens (TopCat.of ℂ))ᵒᵖ} (i : U ⟶ V)
    (s : holomorphicStructureSheafOne.obj.obj U) (x : ↥(unop V)) :
    eval x (holomorphicStructureSheafOne.obj.map i s) =
      eval (Opens.inclusion (leOfHom i.unop) x) s := by rfl

end holomorphicStructureSheafOne

/-- The structure sheaf of the complex manifold `ℂ` is isomorphic to the ring sheaf
on the pinned sections, by keeping each section's underlying function. -/
def holomorphicStructureSheafOneIso :
    holomorphicStructureSheaf 𝓘(ℂ) ℂ ≅ holomorphicStructureSheafOne :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦
      ({
         toFun := fun f ↦ ⟨_, Opens.mem_holomorphicSectionSubring_iff.2
           (isHolomorphicSection_iff_contMDiff.2 (holomorphicStructureSheaf.contMDiff f))⟩
         invFun := fun f ↦ holomorphicStructureSheaf.ofContMDiff f
           (isHolomorphicSection_iff_contMDiff.1
             (Opens.mem_holomorphicSectionSubring_iff.1 f.property))
         left_inv := fun f ↦ holomorphicStructureSheaf.ext fun x ↦
           holomorphicStructureSheaf.ofContMDiff_apply _ _ x
         right_inv := fun f ↦ Subtype.ext (funext fun x ↦
           holomorphicStructureSheaf.ofContMDiff_apply _ _ x)
         map_mul' := fun f g ↦ Subtype.ext (funext (holomorphicStructureSheaf.mul_apply f g))
         map_add' := fun f g ↦ Subtype.ext (funext (holomorphicStructureSheaf.add_apply f g)) } :
        (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj U ≃+*
          (unop U).holomorphicSectionSubring).toCommRingCatIso)
    (by
      intro U V i
      refine CommRingCat.hom_ext (RingHom.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_))
      exact holomorphicStructureSheaf.map_apply i f x)

/-- The comparison `holomorphicStructureSheafOneIso` does not change evaluation at any point. -/
@[simp]
theorem holomorphicStructureSheafOneIso_hom_app_apply {U : (Opens (TopCat.of ℂ))ᵒᵖ}
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).obj.obj U) (x : ↥(unop U)) :
    holomorphicStructureSheafOne.eval x (holomorphicStructureSheafOneIso.hom.hom.app U s) =
      s x := by rfl

end TauCeti
