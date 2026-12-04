/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Morphisms of sheaves of modules on a basis of opens

Let `R` be a sheaf of rings on a topological space `T`, and let `B` be a family of opens of `T`
forming a basis of its topology. A family of `R(B i)`-linear maps `M(B i) → N(B i)` between the
sections of two sheaves of `R`-modules, compatible with restriction along the inclusions
`B i ≤ B j`, extends uniquely to a morphism `M ⟶ N` of sheaves of modules. The underlying morphism
of sheaves of abelian groups is Mathlib's `TopCat.Sheaf.restrictHomEquivHom`; linearity over every
open is checked locally on the basis.

## Main declarations

* `TauCeti.SheafOfModules.homOfIsBasis`: the morphism glued from linear maps on a basis;
* `TauCeti.SheafOfModules.homOfIsBasis_app`: it restricts to the given maps on the basis;
* `TauCeti.SheafOfModules.hom_ext_of_isBasis`: morphisms of sheaves of modules agreeing on the
  sections over a basis are equal.

This file is adapted from `QPainleve.AlgebraicGeometry.Modules.Hom` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v w

noncomputable section

namespace TauCeti.SheafOfModules

variable {T : TopCat.{u}} {R : TopCat.Sheaf RingCat.{v} T} {M N : _root_.SheafOfModules.{u} R}
  {ι : Type w} {B : ι → Opens T} (hB : Opens.IsBasis (Set.range B))

/-- Restriction of sections of a sheaf of modules is semilinear along the restriction of the
sheaf of rings. -/
private lemma presheaf_map_smul (M : _root_.SheafOfModules.{u} R) {U V : (Opens T)ᵒᵖ} (f : U ⟶ V)
    (r : R.obj.obj U) (x : M.val.presheaf.obj U) :
    M.val.presheaf.map f (r • x) = R.obj.map f r • M.val.presheaf.map f x :=
  M.val.map_smul f r x

section

variable (φ : ∀ i,
    M.val.presheaf.obj (op (B i)) →ₗ[R.obj.obj (op (B i))] N.val.presheaf.obj (op (B i)))
  (hφ : ∀ {i j} (f : B i ⟶ B j) (s : M.val.presheaf.obj (op (B j))),
    φ i (M.val.presheaf.map f.op s) = N.val.presheaf.map f.op (φ j s))

/-- The morphism of underlying abelian presheaves glued from the maps `φ i` on the basis. -/
private def homOfIsBasisPresheaf : M.val.presheaf ⟶ N.val.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ ⟨_, N.isSheaf⟩ hB
    { app i := AddCommGrpCat.ofHom (φ i.unop).toAddMonoidHom
      naturality {_ _} f := ConcreteCategory.hom_ext _ _ (hφ f.unop.hom) }

private lemma homOfIsBasisPresheaf_app (i : ι) (x : M.val.presheaf.obj (op (B i))) :
    (homOfIsBasisPresheaf hB φ hφ).app (op (B i)) x = φ i x :=
  ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app _ _ hB _ i) x

private lemma homOfIsBasisPresheaf_smul (U : Opens T) (r : R.obj.obj (op U))
    (x : M.val.presheaf.obj (op U)) :
    (homOfIsBasisPresheaf hB φ hφ).app (op U) (r • x) =
      r • (homOfIsBasisPresheaf hB φ hφ).app (op U) x := by
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun x₀ hx₀ ↦ ?_
  obtain ⟨_, ⟨i, rfl⟩, hi, hiU⟩ := Opens.isBasis_iff_nbhd.mp hB hx₀
  refine ⟨B i, hiU, hi, ?_⟩
  simp only [presheaf_map_smul, ← NatTrans.naturality_apply
    (homOfIsBasisPresheaf hB φ hφ) (homOfLE hiU).op, homOfIsBasisPresheaf_app]
  exact (φ i).map_smul _ _

/-- The morphism of sheaves of modules glued from a family of linear maps `φ i : M(B i) → N(B i)`
on a basis `B` of the topology of `T` which commute with restriction. -/
def homOfIsBasis : M ⟶ N :=
  ⟨PresheafOfModules.homMk (homOfIsBasisPresheaf hB φ hφ)
    (fun U ↦ homOfIsBasisPresheaf_smul hB φ hφ U.unop)⟩

/-- On the sections over a basis open `B i`, the glued morphism is the given map `φ i`. -/
@[simp]
theorem homOfIsBasis_app (i : ι) (x : M.val.presheaf.obj (op (B i))) :
    (homOfIsBasis hB φ hφ).val.app (op (B i)) x = φ i x :=
  homOfIsBasisPresheaf_app hB φ hφ i x

end

include hB in
/-- Two morphisms of sheaves of modules are equal if they agree on the sections over every open of
a basis of the topology of `T`. -/
theorem hom_ext_of_isBasis {f g : M ⟶ N}
    (h : ∀ i (x : M.val.presheaf.obj (op (B i))),
      f.val.app (op (B i)) x = g.val.app (op (B i)) x) :
    f = g := by
  ext1
  apply (PresheafOfModules.toPresheaf R.obj).map_injective
  exact TopCat.Sheaf.hom_ext _ ⟨_, N.isSheaf⟩ hB
    (fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ h i x)

end TauCeti.SheafOfModules
