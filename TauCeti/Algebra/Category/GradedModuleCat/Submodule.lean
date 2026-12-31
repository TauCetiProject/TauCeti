/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Quotient
public import TauCeti.CategoryTheory.Filtration.Basic
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Homogeneous submodules of graded modules, and filtrations by them

A homogeneous submodule `U` of a graded module `M` is a graded module, whose elements of degree `p`
are those of `M` which lie in `U`. This file defines this graded module and its inclusion into `M`.
A graded map to `M` whose range lies in `U` factors uniquely through this inclusion.

A family of homogeneous submodules `U i` of `M`, indexed by a category, with `U i ≤ U j` for every
map `i ⟶ j`, makes `M` a filtered object in graded modules. This is the graded version of
`CategoryTheory.FilteredObject.ofSubmodules`. If the index category is a directed preorder and the
submodules exhaust `M`, then `M` is the colimit of the steps of the filtration, as in
`TauCeti.ModuleCat.submoduleCoconeIsColimit`.

## Main definitions

* `TauCeti.GradedModuleCat.submoduleObj`, `TauCeti.GradedModuleCat.submoduleι`: a homogeneous
  submodule as a graded module, with its inclusion.
* `TauCeti.GradedModuleCat.submoduleLift`: the factorization through this inclusion of a graded map
  whose range lies in the submodule.
* `TauCeti.GradedModuleCat.submoduleFilteredObj`: a graded module, filtered by a family of
  homogeneous submodules.
* `TauCeti.GradedModuleCat.submoduleFilteredHom`: the filtered map given by a graded map which is
  compatible with the families.

## Main results

* `TauCeti.GradedModuleCat.submoduleFilteredObjIsColimit`: a graded module is the colimit of a
  directed family of homogeneous submodules which exhausts it.
-/

public section

noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory Limits _root_.DirectSum

universe v

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  (M : GradedModuleCat.{v} 𝒜)

section Object

variable (U : Submodule A M) (hU : SetLike.IsHomogeneous M.grading.piece U)

/-- A homogeneous submodule of a graded module, as a graded module. -/
abbrev submoduleObj : GradedModuleCat.{v} 𝒜 where
  carrier := U
  grading := M.grading.submodule U hU
  gradedSMul := inferInstance

/-- The inclusion of a homogeneous submodule. -/
def submoduleι : M.submoduleObj U hU ⟶ M :=
  ofHom U.subtype (M.grading.isHomogeneous_subtype _ _)

/-- The linear map underlying `submoduleι` is the inclusion of the submodule. -/
@[simp]
theorem hom_submoduleι : (M.submoduleι U hU).hom = U.subtype :=
  (rfl)

instance : Mono (M.submoduleι U hU) where
  right_cancellation _ _ h := hom_ext <| (LinearMap.cancel_left U.injective_subtype).1 <| by
    simpa only [hom_comp, hom_submoduleι] using congrArg Hom.hom h

variable {M U} {X : GradedModuleCat.{v} 𝒜} (f : X ⟶ M) (hf : LinearMap.range f.hom ≤ U)

/-- A graded map whose range lies in a homogeneous submodule, as a graded map to this submodule. It
is the only factorization of `f` through `submoduleι`, which is a monomorphism. -/
def submoduleLift : X ⟶ M.submoduleObj U hU :=
  ofHom (N := M.submoduleObj U hU)
    (f.hom.codRestrict U fun x ↦ hf (LinearMap.mem_range_self f.hom x))
    (LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
      simpa only [InternalGrading.mem_submodule_piece, add_zero, LinearMap.codRestrict_apply] using
        map_mem f hx)

/-- The linear map underlying `submoduleLift` is the corestriction to the submodule. In particular,
it has the same values as `f`, by `LinearMap.codRestrict_apply`. -/
@[simp]
theorem hom_submoduleLift : (submoduleLift hU f hf).hom =
    f.hom.codRestrict U fun x ↦ hf (LinearMap.mem_range_self f.hom x) :=
  (rfl)

@[reassoc (attr := simp)]
theorem submoduleLift_comp_submoduleι : submoduleLift hU f hf ≫ M.submoduleι U hU = f :=
  hom_ext <| by simp

end Object

section Filtration

variable {I : Type*} [Category* I] {U : I → Submodule A M} (hU : ∀ ⦃i j⦄, (i ⟶ j) → U i ≤ U j)
  (hU' : ∀ i, SetLike.IsHomogeneous M.grading.piece (U i))

/-- A graded module, filtered by a family of homogeneous submodules indexed by a category, with
`U i ≤ U j` whenever there is a map `i ⟶ j`. For a preorder this is an increasing family, and for
`ℤᵒᵖ` a decreasing one. -/
abbrev submoduleFilteredObj : FilteredObject (GradedModuleCat.{v} 𝒜) I where
  X := M
  filtration.toMonoOver :=
    { obj i := MonoOver.mk (M.submoduleι (U i) (hU' i))
      map {i j} f := MonoOver.homMk
        (submoduleLift (X := M.submoduleObj (U i) (hU' i)) (hU' j) (M.submoduleι (U i) (hU' i))
          (by simpa using hU f))
        (submoduleLift_comp_submoduleι _ _ _) }

/-- The inclusion of the step `i` of the filtration is the inclusion of `U i`. -/
@[simp]
theorem stepι_submoduleFilteredObj (i : I) :
    (M.submoduleFilteredObj hU hU').stepι i = M.submoduleι (U i) (hU' i) :=
  ((M.submoduleFilteredObj hU hU').filtration_ι_app i).symm

/-- The linear map underlying the inclusion of the step `i` in the step `j` is the inclusion of
`U i` in `U j`. -/
theorem hom_stepMap_submoduleFilteredObj {i j : I} (f : i ⟶ j) :
    ((M.submoduleFilteredObj hU hU').stepMap f).hom = Submodule.inclusion (hU f) := by
  rw [← FilteredObject.filtrationDiagram_map]
  -- The map of the diagram is a `submoduleLift` by definition of `submoduleFilteredObj`.
  refine (hom_submoduleLift (hU' j) (M.submoduleι (U i) (hU' i)) (by simpa using hU f)).trans
    (LinearMap.ext fun x ↦ Subtype.ext ?_)
  rw [LinearMap.codRestrict_apply, hom_submoduleι, Submodule.subtype_apply,
    Submodule.coe_inclusion]

section Hom

variable {M} {N : GradedModuleCat.{v} 𝒜} {V : I → Submodule A N}
  (hV : ∀ ⦃i j⦄, (i ⟶ j) → V i ≤ V j)
  (hV' : ∀ i, SetLike.IsHomogeneous N.grading.piece (V i)) (f : M ⟶ N)
  (hf : ∀ i, U i ≤ (V i).comap f.hom)

private theorem range_submoduleι_comp_le {U : Submodule A M}
    (hU : SetLike.IsHomogeneous M.grading.piece U) {V : Submodule A N} (f : M ⟶ N)
    (hf : U ≤ V.comap f.hom) : LinearMap.range (M.submoduleι U hU ≫ f).hom ≤ V := by
  simpa [LinearMap.range_comp, Submodule.map_le_iff_le_comap] using hf

/-- A graded map `f : M ⟶ N` which sends `U i` into `V i` for every `i`, as a map of filtered
objects. -/
def submoduleFilteredHom : M.submoduleFilteredObj hU hU' ⟶ N.submoduleFilteredObj hV hV' :=
  FilteredObject.homMk f
    (fun i ↦ submoduleLift (X := M.submoduleObj (U i) (hU' i)) (hV' i)
      (M.submoduleι (U i) (hU' i) ≫ f) (range_submoduleι_comp_le (hU' i) f (hf i)))
    fun _ ↦ submoduleLift_comp_submoduleι _ _ _

@[simp]
theorem submoduleFilteredHom_hom : (submoduleFilteredHom hU hU' hV hV' f hf).hom = f :=
  (rfl)

/-- On every step, `submoduleFilteredHom` has the same values as the given graded map. This is not
a simp lemma, because simp unfolds the types on the left-hand side, which are projections of the
reducible `submoduleFilteredObj`. -/
theorem coe_submoduleFilteredHom_natTrans_app_hom_apply (i : I) (x : U i) :
    (((submoduleFilteredHom hU hU' hV hV' f hf).natTrans.app i).hom x : V i).val = f.hom x := by
  -- The component at `i` is a `submoduleLift` by definition of `submoduleFilteredHom`.
  refine (congrArg Subtype.val (LinearMap.congr_fun (hom_submoduleLift (hV' i)
    (M.submoduleι (U i) (hU' i) ≫ f) (range_submoduleι_comp_le (hU' i) f (hf i))) x)).trans ?_
  simp

/-- The filtered map given by the identity is the identity. -/
@[simp]
theorem submoduleFilteredHom_id (h : ∀ i, U i ≤ (U i).comap (𝟙 M : M ⟶ M).hom) :
    submoduleFilteredHom hU hU' hU hU' (𝟙 M) h = 𝟙 (M.submoduleFilteredObj hU hU') :=
  FilteredObject.hom_ext (submoduleFilteredHom_hom _ _ _ _ _ _)

/-- `submoduleFilteredHom` is compatible with composition. -/
theorem submoduleFilteredHom_comp {P : GradedModuleCat.{v} 𝒜} {W : I → Submodule A P}
    (hW : ∀ ⦃i j⦄, (i ⟶ j) → W i ≤ W j) (hW' : ∀ i, SetLike.IsHomogeneous P.grading.piece (W i))
    (g : N ⟶ P) (hg : ∀ i, V i ≤ (W i).comap g.hom) (hfg : ∀ i, U i ≤ (W i).comap (f ≫ g).hom) :
    submoduleFilteredHom hU hU' hW hW' (f ≫ g) hfg =
      submoduleFilteredHom hU hU' hV hV' f hf ≫ submoduleFilteredHom hV hV' hW hW' g hg :=
  FilteredObject.hom_ext <| by
    rw [FilteredObject.comp_hom, submoduleFilteredHom_hom, submoduleFilteredHom_hom,
      submoduleFilteredHom_hom]

end Hom

end Filtration

section Colimit

variable {ι : Type*} [Preorder ι] {U : ι → Submodule A M} (hU : Monotone U)
  (hU' : ∀ i, SetLike.IsHomogeneous M.grading.piece (U i))
  (s : Cocone (M.submoduleFilteredObj (fun _ _ f ↦ hU f.le) hU').filtrationDiagram)

/-- The leg at `i` of a cocone over the steps of the filtration, as a map on `submoduleObj`, which
is the step `i` by definition of `submoduleFilteredObj`. -/
private def leg (i : ι) : M.submoduleObj (U i) (hU' i) ⟶ s.pt :=
  s.ι.app i

private theorem hom_leg_comp_inclusion (i j : ι) (hij : i ≤ j) :
    (M.leg hU hU' s j).hom ∘ₗ Submodule.inclusion (hU hij) = (M.leg hU hU' s i).hom := by
  rw [← M.hom_stepMap_submoduleFilteredObj (fun _ _ f ↦ hU f.le) hU' (homOfLE hij),
    ← FilteredObject.filtrationDiagram_map]
  exact congrArg Hom.hom (s.w (homOfLE hij))

/-- A map on `M` is compatible with a cocone over the steps of the filtration if and only if its
composites with the inclusions of the submodules `U i` are the legs. -/
private theorem ι_app_comp_eq_iff (m : M ⟶ s.pt) (i : ι) :
    (M.submoduleFilteredObj (fun _ _ f ↦ hU f.le) hU').filtration.ι.app i ≫ m = s.ι.app i ↔
      m.hom ∘ₗ (U i).subtype = (M.leg hU hU' s i).hom := by
  rw [FilteredObject.filtration_ι_app, stepι_submoduleFilteredObj,
    ← hom_submoduleι _ _ (hU' i), ← hom_comp]
  exact hom_injective.eq_iff.symm

variable [IsDirectedOrder ι] (h : ⨆ i, U i = ⊤)

/-- The linear map on `M` glued from the legs of a cocone over the steps of the filtration. -/
private def glue : M →ₗ[A] s.pt :=
  Submodule.iSupLift U hU.directed_le (fun i ↦ (M.leg hU hU' s i).hom)
    (Submodule.eq_comp_inclusion_of_forall_le hU (M.hom_leg_comp_inclusion hU hU' s))
    ⊤ h.ge ∘ₗ (Submodule.topEquiv (R := A) (M := M)).symm.toLinearMap

private theorem glue_comp_subtype (i : ι) :
    M.glue hU hU' s h ∘ₗ (U i).subtype = (M.leg hU hU' s i).hom := by
  ext x
  have hx : (Submodule.topEquiv (R := A)).symm (x : M) = Submodule.inclusion le_top x :=
    Subtype.ext (by simp)
  simp [glue, hx]

private theorem isHomogeneous_glue :
    LinearMap.IsHomogeneous (M.glue hU hU' s h) M.grading.piece s.pt.grading.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun d x hx ↦ by
    have hx' : x ∈ ⨆ i, U i := h ▸ Submodule.mem_top
    obtain _ | _ := isEmpty_or_nonempty ι
    · obtain rfl : x = 0 := by simpa using hx'
      simp
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed U hU.directed_le).1 hx'
    have hg := LinearMap.congr_fun (M.glue_comp_subtype hU hU' s h i) ⟨x, hi⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at hg
    rw [hg, add_zero]
    exact map_mem (M.leg hU hU' s i) ((M.grading.mem_submodule_piece (U i) (hU' i)).2 hx)

/-- A graded module is the colimit of a directed family of homogeneous submodules which exhausts
it. -/
def submoduleFilteredObjIsColimit :
    IsColimit (Cocone.mk M (M.submoduleFilteredObj (fun _ _ f ↦ hU f.le) hU').filtration.ι) where
  desc s := ofHom (M.glue hU hU' s h) (M.isHomogeneous_glue hU hU' s h)
  fac s i := (M.ι_app_comp_eq_iff hU hU' s _ i).2 (M.glue_comp_subtype hU hU' s h i)
  uniq s m hm := hom_ext <| Submodule.hom_ext_of_iSup_eq_top h fun i x hx ↦ by
    have hi := ((M.ι_app_comp_eq_iff hU hU' s m i).1 (hm i)).trans
      (M.glue_comp_subtype hU hU' s h i).symm
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using
      LinearMap.congr_fun hi ⟨x, hx⟩

end Colimit

end TauCeti.GradedModuleCat
