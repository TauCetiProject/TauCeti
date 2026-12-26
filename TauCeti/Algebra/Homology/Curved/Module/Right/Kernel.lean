/-
Copyright (c) 2026 Wentao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.Algebra.Homology.Curved.Module.Right.Graded.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Abelian

import TauCeti.Algebra.Homology.Curved.Module.Right.Submodule

/-!
# Kernels of closed maps of curved right modules

The kernel of a closed map is a homogeneous submodule of its source, and it is stable under the
differential because the map is closed. So it is a curved module with the inherited grading and the
restricted differential, as a case of `TauCeti.CurvedDGRightModuleCat.ofSubmodule`. Its inclusion is
a kernel in the existing closed category.

`kernelEquiv` identifies the carrier of `kernelObj` with the kernel submodule and provides its
inherited right action. The grading and differential equations characterize this curved
object, and `kernelIsLimit` gives the universal property of its inclusion `kernelι`, a
monomorphism (`mono_kernelι`), with induced maps `kernelLift` (unique by `kernelLift_unique`).
`forgetDifferentialKernelIso` identifies its underlying graded object with the graded kernel.
These kernels and their preservation are used by the graded-split exact structure.

## References

* The Tau Ceti contributors, `TauCeti.Algebra.Category.GradedModuleCat.Abelian`.
* L. Positselski, *Differential graded Koszul duality: an introductory survey*, Section 7.6.
-/

public section

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace TauCeti.CurvedDGRightModuleCat

universe u

-- Closed objects keep the original curved-module carrier.
attribute [local implicit_reducible] ForgetEnrichment

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {w : A}
  {h : IsCurvedDGAlgebra 𝒜 d w} {M N : CurvedDGRightModuleCat.{u, u, u} h}
  (f : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M ⟶
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) N)

/-- The curved module carried by the kernel of a closed map, a homogeneous submodule of the source
which is stable under the differential. -/
noncomputable def kernelObj : CurvedDGRightModuleCat.{u, u, u} h :=
  ofSubmodule (LinearMap.ker (closedHom f))
    (fun p x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; simp [hx])
    (fun x hx ↦ by rw [LinearMap.mem_ker] at hx ⊢; rw [← differential_closedHom, hx, map_zero])

/-- The kernel carrier is the kernel submodule. Its linearity characterizes the inherited
right action; consumers use this equivalence rather than unfolding `kernelObj`. -/
noncomputable def kernelEquiv : kernelObj f ≃ₗ[Aᵐᵒᵖ] LinearMap.ker (closedHom f) :=
  ofSubmoduleEquiv _ _ _

/-- The kernel's differential is the source differential on underlying elements. -/
@[simp]
theorem coe_kernelEquiv_differential (x : kernelObj f) :
    (kernelEquiv f ((kernelObj f).differential x) : M) = M.differential (kernelEquiv f x) :=
  coe_ofSubmoduleEquiv_differential _ _ _ x

/-- Homogeneity in the curved kernel is homogeneity in the source under its carrier comparison. -/
@[simp]
theorem mem_kernelObj_grading_iff {p : ℤ} {x : kernelObj f} :
    x ∈ (kernelObj f).grading p ↔ (kernelEquiv f x : M) ∈ M.grading p :=
  mem_ofSubmodule_grading_iff _ _ _

/-- The inclusion of the curved kernel is a closed map. -/
noncomputable def kernelι :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj f) ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M :=
  ofSubmoduleι _ _

/-- The underlying kernel inclusion is its carrier comparison followed by subtype inclusion. -/
@[simp]
theorem hom_kernelι :
    closedHom (kernelι f) =
      (LinearMap.ker (closedHom f)).subtype.comp (kernelEquiv f).toLinearMap :=
  LinearMap.ext (closedHom_ofSubmoduleι_apply _ _)

/-- The kernel inclusion sends an element of the kernel submodule to itself. -/
theorem closedHom_kernelι_kernelEquiv_symm (x : LinearMap.ker (closedHom f)) :
    closedHom (kernelι f) ((kernelEquiv f).symm x) = x := by
  rw [hom_kernelι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, Submodule.subtype_apply]

/-- The underlying kernel inclusion is injective. -/
theorem closedHom_kernelι_injective : Function.Injective (closedHom (kernelι f)) :=
  closedHom_ofSubmoduleι_injective _ _

/-- The kernel inclusion followed by the original map is zero. -/
@[reassoc (attr := simp)]
theorem kernelι_comp : kernelι f ≫ f = 0 := by
  apply closedHom_ext
  intro x
  simp only [closedHom_comp, hom_kernelι, closedHom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply]
  exact (kernelEquiv f x).property

/-- The kernel fork in the closed category of curved right modules. -/
noncomputable def kernelCone : KernelFork f :=
  KernelFork.ofι (kernelι f) (kernelι_comp f)

/-- The point of the sealed kernel fork is the characteristic kernel object. -/
@[simp]
theorem kernelCone_pt : (kernelCone f).pt =
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj f) :=
  (rfl)

/-- The kernel fork's projection is the characteristic inclusion after identifying its point. -/
@[simp]
theorem kernelCone_ι : eqToHom (kernelCone_pt f).symm ≫ (kernelCone f).ι = kernelι f := by
  -- This is the defining constructor equation, including its point transport.
  change (𝟙 (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj f))) ≫
    kernelι f = kernelι f
  exact Category.id_comp _

/-- The curved kernel inclusion satisfies the kernel universal property. -/
noncomputable def kernelIsLimit : IsLimit (kernelCone f) :=
  KernelFork.IsLimit.ofι (kernelι f) (kernelι_comp f)
    (fun g hg ↦ closedHomOf
      ((kernelEquiv f).symm.toLinearMap.comp
        (LinearMap.codRestrict (LinearMap.ker (closedHom f)) (closedHom g) fun x ↦ by
          rw [LinearMap.mem_ker]
          have hs := congrArg (fun l ↦ closedHom l x) hg
          simpa only [closedHom_comp, LinearMap.comp_apply, closedHom_zero, LinearMap.zero_apply]
            using hs))
      (fun _ _ hx ↦ (mem_kernelObj_grading_iff f).mpr (by
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
          LinearMap.codRestrict_apply] using closedHom_mem g hx))
      (fun x ↦ by
        apply (kernelEquiv f).injective
        apply Subtype.ext
        simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, coe_kernelEquiv_differential,
          LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply]
          using differential_closedHom g x))
    (fun g hg ↦ by
      apply closedHom_ext
      intro x
      simp only [closedHom_comp, hom_kernelι, closedHom_closedHomOf, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply,
        Submodule.subtype_apply])
    (fun g hg m hm ↦ by
      apply closedHom_ext
      intro x
      apply (kernelEquiv f).injective
      apply Subtype.ext
      have hs := congrArg (fun l ↦ closedHom l x) hm
      simp only [closedHom_comp, hom_kernelι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Submodule.subtype_apply] at hs
      simpa only [closedHom_closedHomOf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.codRestrict_apply] using hs)

/-- The closed map into the curved kernel of `f` induced by a closed map `g` with `g ≫ f = 0`. -/
noncomputable def kernelLift {P : CurvedDGRightModuleCat.{u, u, u} h}
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) (hg : g ≫ f = 0) :
    ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj f) :=
  (KernelFork.IsLimit.lift' (kernelIsLimit f) g hg).val

/-- The induced map into the curved kernel followed by the kernel inclusion is the original map. -/
@[reassoc (attr := simp)]
theorem kernelLift_kernelι {P : CurvedDGRightModuleCat.{u, u, u} h}
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) (hg : g ≫ f = 0) :
    kernelLift f g hg ≫ kernelι f = g :=
  (KernelFork.IsLimit.lift' (kernelIsLimit f) g hg).property

/-- On elements, the induced map into the curved kernel followed by the kernel inclusion is the
original map. -/
theorem closedHom_kernelι_kernelLift_apply {P : CurvedDGRightModuleCat.{u, u, u} h}
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) (hg : g ≫ f = 0) (x : P) :
    closedHom (kernelι f) (closedHom (kernelLift f g hg) x) = closedHom g x := by
  rw [← LinearMap.comp_apply, ← closedHom_comp, kernelLift_kernelι]

/-- The curved kernel inclusion is a monomorphism in the closed category. -/
instance mono_kernelι : Mono (kernelι f) :=
  ⟨fun _ _ hg ↦ closedHom_ext fun x ↦ closedHom_kernelι_injective f <| by
    rw [← LinearMap.comp_apply, ← closedHom_comp, hg, closedHom_comp, LinearMap.comp_apply]⟩

/-- The induced map into the curved kernel is the unique map whose composite with the kernel
inclusion is the original map. -/
theorem kernelLift_unique {P : CurvedDGRightModuleCat.{u, u, u} h}
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) (hg : g ≫ f = 0)
    (l : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj f))
    (hl : l ≫ kernelι f = g) : l = kernelLift f g hg :=
  (cancel_mono (kernelι f)).1 (hl.trans (kernelLift_kernelι f g hg).symm)

/-- The kernel-submodule element underlying the image of an induced map into the curved kernel is
the image of the original map. This is the simp normal form of
`closedHom_kernelι_kernelLift_apply`, after `hom_kernelι` unfolds the kernel inclusion. -/
@[simp]
theorem coe_kernelEquiv_closedHom_kernelLift_apply {P : CurvedDGRightModuleCat.{u, u, u} h}
    (g : ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) P ⟶
      ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) M) (hg : g ≫ f = 0) (x : P) :
    (kernelEquiv f (closedHom (kernelLift f g hg) x) : M) = closedHom g x := by
  simpa only [hom_kernelι, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.subtype_apply] using closedHom_kernelι_kernelLift_apply f g hg x

/-- The closed category of curved right modules has kernels. -/
noncomputable instance : HasKernels
    (ForgetEnrichment (CochainComplex (ModuleCat R) ℤ) (CurvedDGRightModuleCat.{u, u, u} h)) :=
  ⟨fun f ↦ HasLimit.mk ⟨_, kernelIsLimit f⟩⟩

/-- Forgetting the differential of the curved kernel gives the usual graded kernel. -/
noncomputable def forgetDifferentialKernelIso :
    (forgetDifferential (h := h)).obj
        (ForgetEnrichment.of (CochainComplex (ModuleCat R) ℤ) (kernelObj f)) ≅
      GradedModuleCat.kernelObj ((forgetDifferential (h := h)).map f) :=
  GradedModuleCat.isoMk (kernelEquiv f) fun p x ↦ by
    refine Iff.trans ?_ (InternalGrading.mem_ker_piece _ _).symm
    -- `isoMk` fixes the elements' types in the forgetful objects. Their object equalities
    -- cannot rewrite these dependent predicates without a transport; reduce only the
    -- forgetful grading views, retaining the sealed kernel and its characteristic API.
    change x ∈ (toGradedModuleCat (kernelObj f)).grading.piece p ↔
      (kernelEquiv f x : M) ∈ (toGradedModuleCat M).grading.piece p
    rw [toGradedModuleCat_piece, toGradedModuleCat_piece, mem_kernelObj_grading_iff]

/-- The graded comparison is the kernel's characteristic carrier equivalence. -/
@[simp]
theorem forgetDifferentialKernelIso_hom_hom :
    (forgetDifferentialKernelIso f).hom.hom = (kernelEquiv f).toLinearMap := by
  simp only [forgetDifferentialKernelIso, GradedModuleCat.isoMk_hom_hom]

/-- The graded forgetful functor preserves the kernel of a closed map. -/
noncomputable instance : PreservesLimit (parallelPair f 0) (forgetDifferential (h := h)) := by
  refine preservesLimit_of_preserves_limit_cone (kernelIsLimit f)
    (((kernelCone f).isLimitMapConeEquiv (forgetDifferential (h := h))).symm ?_)
  let e : (kernelCone f).map (forgetDifferential (h := h)) ≅
      GradedModuleCat.kernelCone ((forgetDifferential (h := h)).map f) :=
    Fork.ext (forgetDifferentialKernelIso f) (by
      apply GradedModuleCat.hom_ext
      rw [GradedModuleCat.hom_comp, forgetDifferentialKernelIso_hom_hom, KernelFork.map_ι]
      -- Rewriting the graded map's `hom` changes the subtype carrier while the target
      -- of `kernelEquiv` stays fixed; Lean rejects that dependent rewrite motive.
      -- Align only this foreign cone/forgetful boundary, then use the characteristic
      -- map equation. The sealed kernel object's construction is never unfolded.
      change (LinearMap.ker (closedHom f)).subtype.comp (kernelEquiv f).toLinearMap =
        closedHom (kernelι f)
      exact (hom_kernelι f).symm)
  exact (IsLimit.equivIsoLimit e).symm
    (GradedModuleCat.kernelIsLimit ((forgetDifferential (h := h)).map f))

end TauCeti.CurvedDGRightModuleCat
