/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import TauCeti.Algebra.Category.GradedModuleCat.Basic
public import TauCeti.Algebra.Module.GradedModule.Quotient
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Homogeneous submodules of graded modules, and their directed unions

A homogeneous submodule `U` of a graded module `M` is a graded module, whose elements of degree `p`
are those of `M` which lie in `U`. This file defines this graded module and its inclusion into `M`.
A graded map to `M` whose range lies in `U` factors uniquely through this inclusion.

An increasing family of homogeneous submodules is a diagram of graded modules. If the index set is
directed and the submodules exhaust `M`, then `M` is the colimit of this diagram. This is the graded
version of `TauCeti.ModuleCat.submoduleCoconeIsColimit`.

## Main definitions

* `TauCeti.GradedModuleCat.submoduleObj`, `TauCeti.GradedModuleCat.submoduleι`: a homogeneous
  submodule as a graded module, with its inclusion.
* `TauCeti.GradedModuleCat.submoduleLift`: the factorization through this inclusion of a graded map
  whose range lies in the submodule.
* `TauCeti.GradedModuleCat.submoduleFunctor`, `TauCeti.GradedModuleCat.submoduleCocone`: the diagram
  given by an increasing family of homogeneous submodules, and the cocone of inclusions.
* `TauCeti.GradedModuleCat.submoduleFunctorMap`: the map of diagrams induced by a graded map which
  is compatible with the families.

## Main results

* `TauCeti.GradedModuleCat.submoduleCoconeIsColimit`: a graded module is the colimit of a directed
  family of homogeneous submodules which exhausts it.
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

section Diagram

variable {ι : Type*} [Preorder ι] {U : ι → Submodule A M} (hU : Monotone U)
  (hU' : ∀ i, SetLike.IsHomogeneous M.grading.piece (U i))

/-- The diagram of graded modules given by an increasing family of homogeneous submodules, with the
inclusions as transition maps. Its objects compute during type inference, agreeing with
`submoduleObj` in morphism types. -/
@[expose, implicit_reducible]
def submoduleFunctor : ι ⥤ GradedModuleCat.{v} 𝒜 where
  obj i := M.submoduleObj (U i) (hU' i)
  map {i j} f := submoduleLift (hU' j) (M.submoduleι (U i) (hU' i)) (by simpa using hU f.le)
  map_id i := (cancel_mono (M.submoduleι (U i) (hU' i))).1 (by simp)
  map_comp {_ _ l} _ _ := (cancel_mono (M.submoduleι (U l) (hU' l))).1 (by simp)

@[simp]
theorem submoduleFunctor_obj (i : ι) :
    (M.submoduleFunctor hU hU').obj i = M.submoduleObj (U i) (hU' i) :=
  rfl

/-- The transition maps of `submoduleFunctor` are the inclusions. -/
@[simp]
theorem hom_submoduleFunctor_map {i j : ι} (f : i ⟶ j) :
    ((M.submoduleFunctor hU hU').map f).hom = Submodule.inclusion (hU f.le) := by
  simp only [submoduleFunctor, hom_submoduleLift, hom_submoduleι]
  exact LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [LinearMap.codRestrict_apply, Submodule.subtype_apply, Submodule.coe_inclusion]

/-- The inclusions of an increasing family of homogeneous submodules of `M`, as a cocone with
point `M`. Its point computes during type inference, agreeing with `M` in morphism types. -/
@[expose, implicit_reducible, simps]
def submoduleCocone : Cocone (M.submoduleFunctor hU hU') where
  pt := M
  ι := { app i := M.submoduleι (U i) (hU' i) }

instance (i : ι) : Mono ((M.submoduleCocone hU hU').ι.app i) :=
  inferInstanceAs (Mono (M.submoduleι (U i) (hU' i)))

instance {i j : ι} (f : i ⟶ j) : Mono ((M.submoduleFunctor hU hU').map f) :=
  mono_of_mono_fac ((M.submoduleCocone hU hU').w f)

section Map

variable {M} {N P : GradedModuleCat.{v} 𝒜} {V : ι → Submodule A N} (hV : Monotone V)
  (hV' : ∀ i, SetLike.IsHomogeneous N.grading.piece (V i)) {W : ι → Submodule A P}
  (hW : Monotone W) (hW' : ∀ i, SetLike.IsHomogeneous P.grading.piece (W i))

/-- The map of diagrams induced by a graded map `f : M ⟶ N` which sends `U i` into `V i` for
every `i`. -/
def submoduleFunctorMap (f : M ⟶ N) (hf : ∀ i, U i ≤ (V i).comap f.hom) :
    M.submoduleFunctor hU hU' ⟶ N.submoduleFunctor hV hV' where
  app i := submoduleLift (hV' i) (M.submoduleι (U i) (hU' i) ≫ f) <| by
    simpa [LinearMap.range_comp, Submodule.map_le_iff_le_comap] using hf i
  naturality i j g := (cancel_mono (N.submoduleι (V j) (hV' j))).1 <| by simp [submoduleFunctor]

/-- The components of `submoduleFunctorMap` are restrictions of the given graded map. -/
@[reassoc (attr := simp)]
theorem submoduleFunctorMap_app_comp_submoduleι (f : M ⟶ N) (hf : ∀ i, U i ≤ (V i).comap f.hom)
    (i : ι) : (submoduleFunctorMap hU hU' hV hV' f hf).app i ≫ N.submoduleι (V i) (hV' i) =
      M.submoduleι (U i) (hU' i) ≫ f := by
  simp only [submoduleFunctorMap, submoduleLift_comp_submoduleι]

@[simp]
theorem submoduleFunctorMap_id (h : ∀ i, U i ≤ (U i).comap (𝟙 M : M ⟶ M).hom) :
    submoduleFunctorMap hU hU' hU hU' (𝟙 M) h = 𝟙 _ := by
  ext i : 2
  exact (cancel_mono (M.submoduleι (U i) (hU' i))).1 (by simp)

/-- `submoduleFunctorMap` is compatible with composition. -/
theorem submoduleFunctorMap_comp (f : M ⟶ N) (g : N ⟶ P) (hf : ∀ i, U i ≤ (V i).comap f.hom)
    (hg : ∀ i, V i ≤ (W i).comap g.hom) (hfg : ∀ i, U i ≤ (W i).comap (f ≫ g).hom) :
    submoduleFunctorMap hU hU' hW hW' (f ≫ g) hfg =
      submoduleFunctorMap hU hU' hV hV' f hf ≫ submoduleFunctorMap hV hV' hW hW' g hg := by
  ext i : 2
  exact (cancel_mono (P.submoduleι (W i) (hW' i))).1 (by simp)

end Map

/-- The leg at `i` of a cocone over `submoduleFunctor`, as a linear map on `U i`. -/
private def leg (s : Cocone (M.submoduleFunctor hU hU')) (i : ι) : U i →ₗ[A] s.pt :=
  (s.ι.app i).hom

private theorem leg_comp_inclusion (s : Cocone (M.submoduleFunctor hU hU')) (i j : ι)
    (hij : i ≤ j) : M.leg hU hU' s j ∘ₗ Submodule.inclusion (hU hij) = M.leg hU hU' s i := by
  simpa only [leg, hom_comp, hom_submoduleFunctor_map] using congrArg Hom.hom (s.w (homOfLE hij))

/-- The linear map on `M` glued from the legs of a cocone over `submoduleFunctor`. -/
private def glue [IsDirectedOrder ι] (h : ⨆ i, U i = ⊤) (s : Cocone (M.submoduleFunctor hU hU')) :
    M →ₗ[A] s.pt :=
  Submodule.iSupLift U hU.directed_le (M.leg hU hU' s)
    (Submodule.eq_comp_inclusion_of_forall_le hU (M.leg_comp_inclusion hU hU' s)) ⊤ h.ge ∘ₗ
    (Submodule.topEquiv (R := A) (M := M)).symm.toLinearMap

private theorem glue_comp_subtype [IsDirectedOrder ι] (h : ⨆ i, U i = ⊤)
    (s : Cocone (M.submoduleFunctor hU hU')) (i : ι) :
    M.glue hU hU' h s ∘ₗ (U i).subtype = M.leg hU hU' s i := by
  ext x
  have hx : (Submodule.topEquiv (R := A)).symm (x : M) = Submodule.inclusion le_top x :=
    Subtype.ext (by simp)
  simp [glue, hx]

private theorem isHomogeneous_glue [IsDirectedOrder ι] (h : ⨆ i, U i = ⊤)
    (s : Cocone (M.submoduleFunctor hU hU')) :
    LinearMap.IsHomogeneous (M.glue hU hU' h s) M.grading.piece s.pt.grading.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun d x hx ↦ by
    have hx' : x ∈ ⨆ i, U i := h ▸ Submodule.mem_top
    obtain _ | _ := isEmpty_or_nonempty ι
    · obtain rfl : x = 0 := by simpa using hx'
      simp
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed U hU.directed_le).1 hx'
    have hg := LinearMap.congr_fun (M.glue_comp_subtype hU hU' h s i) ⟨x, hi⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply] at hg
    rw [hg, leg, add_zero]
    exact map_mem (s.ι.app i) ((M.grading.mem_submodule_piece (U i) (hU' i)).2 hx)

/-- A graded module is the colimit of a directed family of homogeneous submodules which exhausts
it. -/
def submoduleCoconeIsColimit [IsDirectedOrder ι] (h : ⨆ i, U i = ⊤) :
    IsColimit (M.submoduleCocone hU hU') where
  desc s := ofHom (M.glue hU hU' h s) (M.isHomogeneous_glue hU hU' h s)
  fac s i := hom_ext <| by
    simpa only [hom_comp, submoduleCocone_ι_app, hom_submoduleι, leg] using
      M.glue_comp_subtype hU hU' h s i
  uniq s m hm := hom_ext <| Submodule.hom_ext_of_iSup_eq_top h fun i x hx ↦ by
    have hi : m.hom ∘ₗ (U i).subtype = M.glue hU hU' h s ∘ₗ (U i).subtype := by
      rw [glue_comp_subtype]
      simpa only [hom_comp, submoduleCocone_ι_app, hom_submoduleι, leg] using
        congrArg Hom.hom (hm i)
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using LinearMap.congr_fun hi ⟨x, hx⟩

end Diagram

end TauCeti.GradedModuleCat
