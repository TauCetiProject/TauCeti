/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Morphisms of module sheaves on a basis of opens

Let `B` be a family of opens of a scheme `X` forming a basis of its topology. A family of
`Γ(X, B i)`-linear maps `Γ(M, B i) → Γ(N, B i)` between the sections of two `𝒪_X`-modules,
compatible with restriction along the inclusions `B i ≤ B j`, extends uniquely to a morphism
`M ⟶ N` of `𝒪_X`-modules. The underlying morphism of sheaves of abelian groups is Mathlib's
`TopCat.Sheaf.restrictHomEquivHom`; linearity over every open is checked locally on the basis.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.homOfIsBasis`: the morphism glued from linear maps on a basis;
* `AlgebraicGeometry.Scheme.Modules.homOfIsBasis_app`: it restricts to the given maps on the basis;
* `AlgebraicGeometry.Scheme.Modules.hom_ext_of_isBasis`: morphisms of `𝒪_X`-modules agreeing on the
  sections over a basis are equal.

This file is adapted from `QPainleve.AlgebraicGeometry.Modules.Hom` in
[QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache 2.0).
-/

public section

open CategoryTheory Opposite TopologicalSpace

universe u v

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M N : X.Modules} {ι : Type v} {B : ι → X.Opens}
  (hB : Opens.IsBasis (Set.range B))

section

variable (φ : ∀ i, Γ(M, B i) →ₗ[Γ(X, B i)] Γ(N, B i))
  (hφ : ∀ {i j} (f : B i ⟶ B j) (s : Γ(M, B j)),
    φ i (M.presheaf.map f.op s) = N.presheaf.map f.op (φ j s))

/-- The morphism of underlying abelian presheaves glued from the maps `φ i` on the basis. -/
private def homOfIsBasisPresheaf : M.presheaf ⟶ N.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ ⟨_, N.isSheaf⟩ hB
    { app i := AddCommGrpCat.ofHom (φ i.unop).toAddMonoidHom
      naturality {_ _} f := ConcreteCategory.hom_ext _ _ (hφ f.unop.hom) }

private lemma homOfIsBasisPresheaf_app (i : ι) (x : Γ(M, B i)) :
    (homOfIsBasisPresheaf hB φ hφ).app (op (B i)) x = φ i x :=
  ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app _ _ hB _ i) x

private lemma homOfIsBasisPresheaf_smul (U : X.Opens) (r : Γ(X, U)) (x : Γ(M, U)) :
    (homOfIsBasisPresheaf hB φ hφ).app (op U) (r • x) =
      r • (homOfIsBasisPresheaf hB φ hφ).app (op U) x := by
  refine TopCat.Presheaf.IsSheaf.section_ext N.isSheaf fun x₀ hx₀ ↦ ?_
  obtain ⟨_, ⟨i, rfl⟩, hi, hiU⟩ := Opens.isBasis_iff_nbhd.mp hB hx₀
  refine ⟨B i, hiU, hi, ?_⟩
  simp only [N.map_smul, ← NatTrans.naturality_apply
    (homOfIsBasisPresheaf hB φ hφ) (homOfLE hiU).op, M.map_smul,
    homOfIsBasisPresheaf_app]
  exact (φ i).map_smul _ _

/-- The morphism of `𝒪_X`-modules glued from a family of linear maps `φ i : Γ(M, B i) → Γ(N, B i)`
on a basis `B` of the topology of `X` which commute with restriction. -/
def homOfIsBasis : M ⟶ N :=
  ⟨PresheafOfModules.homMk (homOfIsBasisPresheaf hB φ hφ)
    (fun U ↦ homOfIsBasisPresheaf_smul hB φ hφ U.unop)⟩

/-- On the sections over a basis open `B i`, the glued morphism is the given map `φ i`. -/
@[simp]
theorem homOfIsBasis_app (i : ι) (x : Γ(M, B i)) :
    (homOfIsBasis hB φ hφ).app (B i) x = φ i x :=
  homOfIsBasisPresheaf_app hB φ hφ i x

end

include hB in
/-- Two morphisms of `𝒪_X`-modules are equal if they agree on the sections over every open of a
basis of the topology of `X`. -/
theorem hom_ext_of_isBasis {f g : M ⟶ N}
    (h : ∀ i (x : Γ(M, B i)), f.app (B i) x = g.app (B i) x) : f = g := by
  apply (toPresheaf X).map_injective
  exact TopCat.Sheaf.hom_ext _ ⟨_, N.isSheaf⟩ hB
    (fun i ↦ ConcreteCategory.hom_ext _ _ (h i))

end AlgebraicGeometry.Scheme.Modules
