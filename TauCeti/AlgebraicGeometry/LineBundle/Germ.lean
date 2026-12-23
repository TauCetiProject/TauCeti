/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicGeometry.Modules.GenericSections
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
public import TauCeti.AlgebraicGeometry.Modules.RationalFunctions

/-!
# Sections of line bundles on integral schemes

A section of a line bundle on an integral scheme is determined by its restriction to any
nonempty open subset, and even by its germ at any point of its domain. In particular, the
map to the generic stalk is injective, so a subsheaf of a line bundle with zero generic stalk is
zero (`isZero_of_mono_of_subsingleton_stalk_genericPoint`). A rational section is regular on an
open subset exactly when it comes from the stalk at every point of that subset
(`mem_range_genericPoint_germ_iff`). These are the uniqueness and gluing inputs for realizing a
line bundle as a subsheaf of rational sections in the divisor--line-bundle correspondence.

The statements require only integrality; no Noetherian, dimension, or properness
hypotheses are needed.

See Hartshorne, *Algebraic Geometry*, II.6, for the rational-section construction of the
divisor associated with a line bundle. The local regularity argument extends the gluing argument
of `TauCeti.AlgebraicGeometry.Scheme.exists_germToFunctionField_eq_of_forall_mem_range`
from regular functions to line-bundle sections.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X]

private theorem map_injective_on_chart (L : InvertibleSheaf X) {T U V : X.Opens}
    (e : L.obj.over T ≅ SheafOfModules.unit (X.ringCatSheaf.over T))
    (i : V ⟶ U) (hU : U ≤ T) [Nonempty V] :
    Function.Injective (L.obj.presheaf.map i.op) := by
  let e' : (L.obj.over T).val.presheaf ≅
      (SheafOfModules.unit (X.ringCatSheaf.over T)).val.presheaf :=
    (SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso e
  let A : Over T := Over.mk (homOfLE hU)
  let B : Over T := Over.mk (homOfLE (i.le.trans hU))
  let f : B ⟶ A := Over.homMk i
  -- On the slice site, the restricted module and the unit evaluate as the original
  -- module and structure sheaf at the domain of the `Over` object.
  have hnat (s : Γ(L.obj, U)) :
      e'.hom.app (op B) (L.obj.presheaf.map i.op s) =
        X.presheaf.map i.op (e'.hom.app (op A) s) :=
    e'.hom.naturality_apply f.op s
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (e'.hom.app (op A))).injective
  apply AlgebraicGeometry.map_injective_of_isIntegral X i
  rw [← hnat, ← hnat, hab]

/-- Restricting sections of a line bundle on an integral scheme to a nonempty open subset
is injective. -/
theorem map_injective_of_isIntegral (L : InvertibleSheaf X) {U V : X.Opens} (i : V ⟶ U)
    [Nonempty V] : Function.Injective (L.obj.presheaf.map i.op) := by
  classical
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let W : t.I → X.Opens := fun j ↦ U ⊓ t.X j
  intro a b hab
  apply TopCat.Sheaf.eq_of_locally_eq'
    (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    W U (fun _ ↦ homOfLE inf_le_left)
  · intro x hx
    have hcover := (Opens.coversTop_iff (X : Type u) t.X).mp t.coversTop
    rw [IsOpenCover] at hcover
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨j, hx, hj⟩
  · intro j
    by_cases hW : Nonempty (W j)
    · let := hW
      let Z : X.Opens := V ⊓ W j
      have : Nonempty Z := ⟨⟨genericPoint X,
        Scheme.genericPoint_mem V, Scheme.genericPoint_mem (W j)⟩⟩
      apply map_injective_on_chart L
        ((t.iso j).symm ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit (X.ringCatSheaf.over (t.X j)))
        (homOfLE (inf_le_right : Z ≤ W j)) inf_le_right
      have h := congrArg (L.obj.presheaf.map (homOfLE (inf_le_left : Z ≤ V)).op) hab
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp] at h ⊢
      exact h
    · apply TopCat.Presheaf.section_ext
        (⟨L.obj.presheaf, L.obj.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      intro x hx
      exact (hW ⟨⟨x, hx⟩⟩).elim

/-- A section of a line bundle on an integral scheme is determined by its germ at any
point of its domain. At the generic point this embeds sections into rational sections. -/
theorem germ_injective_of_isIntegral (L : InvertibleSheaf X) {U : X.Opens} (x : X)
    (hx : x ∈ U) :
    Function.Injective (L.obj.presheaf.germ U x hx) := by
  intro a b hab
  obtain ⟨V, hxV, i, j, h⟩ := L.obj.presheaf.germ_eq x hx hx a b hab
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  exact L.map_injective_of_isIntegral i (by simpa only [Subsingleton.elim j i] using h)

/-- **Line bundles on an integral scheme are torsion-free**: an `𝒪_X`-module mapping
monomorphically to a line bundle is zero when its stalk at the generic point is zero. -/
theorem isZero_of_mono_of_subsingleton_stalk_genericPoint (L : InvertibleSheaf X) {M : X.Modules}
    (f : M ⟶ L.obj) [Mono f] [Subsingleton (M.presheaf.stalk (genericPoint X))] :
    Limits.IsZero M := by
  refine M.isZero_iff_forall_subsingleton_stalk.2 fun y ↦ subsingleton_of_forall_eq 0 fun m ↦ ?_
  obtain ⟨U, hyU, s, rfl⟩ := M.presheaf.exists_germ_eq m
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  have hη := Scheme.genericPoint_mem U
  -- the image of `s` in `L` has zero germ at the generic point
  have hs : f.app U s = 0 := L.germ_injective_of_isIntegral (genericPoint X) hη <| by
    rw [← Scheme.Modules.Hom.stalkₗ_germ, Subsingleton.elim (M.presheaf.germ U _ hη s) 0, map_zero,
      map_zero]
  rw [f.app_injective_of_mono U (hs.trans (map_zero _).symm), map_zero]

/-- A rational section of a line bundle is regular on a nonempty open subset if and only if
it lies in the image of the stalk at every point of that open subset. The local images are taken
under specialization to the generic stalk. -/
theorem mem_range_genericPoint_germ_iff (L : InvertibleSheaf X) {U : X.Opens}
    [Nonempty U] (q : L.obj.presheaf.stalk (genericPoint X)) :
    q ∈ Set.range (L.obj.presheaf.germ U (genericPoint X) (Scheme.genericPoint_mem U)) ↔
      ∀ x ∈ U, q ∈ Set.range
        (L.obj.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x))) := by
  exact L.obj.mem_range_sections_iff_forall_mem_range_stalk
    (fun V _ ↦ L.obj.presheaf.germ V (genericPoint X) (Scheme.genericPoint_mem V))
    (fun x ↦ L.obj.presheaf.stalkSpecializes ((genericPoint_spec X).specializes (Set.mem_univ x)))
    (fun V _ ↦ L.germ_injective_of_isIntegral (genericPoint X) (Scheme.genericPoint_mem V))
    (fun _ _ _ hx s ↦ ConcreteCategory.congr_hom (L.obj.presheaf.germ_stalkSpecializes hx _) s) q

end TauCeti.AlgebraicGeometry.InvertibleSheaf
