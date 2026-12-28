/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.CategoryTheory.Limits.Shapes.WidePullback.Basic

/-!
# Wide pullbacks of open subschemes

Given a finite family of coordinatewise open immersions `u j : Y j ⟶ Z j` over a base scheme
`X`, with `u j ≫ g j = f j`, the induced morphism `widePullbackMap f g u hu` identifies the
wide pullback `widePullback X Y f` with the open subscheme `widePullbackOpensRange g u` of
`widePullback X Z g` where every projection lands in `Set.range (u j)`
(`widePullbackIsoOpensRange`, `isOpenImmersion_widePullbackMap`).
-/

public section

open CategoryTheory Limits _root_.AlgebraicGeometry TauCeti.CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry

section OpenImmersion

variable {X : Scheme.{u}} {J : Type} [Finite J] {Y Z : J → Scheme.{u}}
  (f : ∀ j : J, Y j ⟶ X) (g : ∀ j : J, Z j ⟶ X) (u : ∀ j : J, Y j ⟶ Z j)
  [∀ j : J, IsOpenImmersion (u j)]

/-- The open subscheme of `widePullback X Z g` where every `j`-th projection lands in the range
of `u j`. -/
noncomputable def widePullbackOpensRange : (widePullback X Z g).Opens where
  carrier := ⋂ j : J, (WidePullback.π g j) ⁻¹' Set.range (u j)
  is_open' := isOpen_iInter_of_finite fun j ↦
    (u j).isOpenEmbedding.isOpen_range.preimage (WidePullback.π g j).continuous

@[simp]
theorem mem_widePullbackOpensRange_iff (x : ↑(widePullback X Z g)) :
    x ∈ widePullbackOpensRange g u ↔ ∀ j : J, WidePullback.π g j x ∈ Set.range (u j) :=
  Set.mem_iInter

variable (hu : ∀ j : J, u j ≫ g j = f j)

/-- A coordinatewise family of open immersions identifies `widePullback X Y f` with the open
subscheme `widePullbackOpensRange g u` of `widePullback X Z g`. -/
noncomputable def widePullbackIsoOpensRange :
    widePullback X Y f ≅ (widePullbackOpensRange g u).toScheme :=
  let U := widePullbackOpensRange g u
  let α : widePullback X Y f ⟶ U.toScheme :=
    IsOpenImmersion.lift U.ι (widePullbackMap f g u hu) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      rw [SetLike.mem_coe, mem_widePullbackOpensRange_iff]
      intro j
      refine ⟨WidePullback.π f j w, ?_⟩
      have hπ := congrArg (fun k ↦ k w) (widePullbackMap_π f g u hu j)
      simpa only [Scheme.Hom.comp_apply] using hπ.symm)
  let v : ∀ j : J, U.toScheme ⟶ Y j := fun j ↦
    IsOpenImmersion.lift (u j) (U.ι ≫ WidePullback.π g j) (by
      rintro _ ⟨t, rfl⟩
      have ht : U.ι t ∈ U := by rw [← SetLike.mem_coe, ← U.range_ι]; exact ⟨t, rfl⟩
      simpa only [Scheme.Hom.comp_apply] using (mem_widePullbackOpensRange_iff g u (U.ι t)).mp ht j)
  have hv (j : J) : v j ≫ u j = U.ι ≫ WidePullback.π g j := IsOpenImmersion.lift_fac _ _ _
  let β : U.toScheme ⟶ widePullback X Y f :=
    WidePullback.lift (U.ι ≫ WidePullback.base g) v (fun j ↦ by
      calc v j ≫ f j = v j ≫ u j ≫ g j := by rw [hu j]
        _ = U.ι ≫ WidePullback.base g := by
          rw [← Category.assoc, hv j, Category.assoc, WidePullback.π_arrow])
  { hom := α
    inv := β
    hom_inv_id := by
      ext j <;> [rw [← cancel_mono (u j)]; skip] <;>
        simp [α, β, hv]
    inv_hom_id := by
      rw [← cancel_mono U.ι]
      ext j <;> simp [α, β, hv] }

@[reassoc (attr := simp)]
theorem widePullbackIsoOpensRange_hom_ι :
    (widePullbackIsoOpensRange f g u hu).hom ≫ (widePullbackOpensRange g u).ι =
      widePullbackMap f g u hu :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem widePullbackIsoOpensRange_inv_map :
    (widePullbackIsoOpensRange f g u hu).inv ≫ widePullbackMap f g u hu =
      (widePullbackOpensRange g u).ι := by
  rw [← widePullbackIsoOpensRange_hom_ι f g u hu, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem widePullbackIsoOpensRange_inv_base :
    (widePullbackIsoOpensRange f g u hu).inv ≫ WidePullback.base f =
      (widePullbackOpensRange g u).ι ≫ WidePullback.base g := by
  rw [← widePullbackMap_base f g u hu, widePullbackIsoOpensRange_inv_map_assoc]

@[reassoc (attr := simp)]
theorem widePullbackIsoOpensRange_inv_π (j : J) :
    (widePullbackIsoOpensRange f g u hu).inv ≫ WidePullback.π f j ≫ u j =
      (widePullbackOpensRange g u).ι ≫ WidePullback.π g j := by
  rw [← widePullbackMap_π f g u hu j, widePullbackIsoOpensRange_inv_map_assoc]

/-- A coordinatewise family of open immersions induces an open immersion on wide pullbacks. -/
instance isOpenImmersion_widePullbackMap : IsOpenImmersion (widePullbackMap f g u hu) := by
  rw [← widePullbackIsoOpensRange_hom_ι f g u hu]
  infer_instance

@[simp]
theorem opensRange_widePullbackMap :
    (widePullbackMap f g u hu).opensRange = widePullbackOpensRange g u := by
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_opensRange, ← Scheme.Opens.range_ι (widePullbackOpensRange g u)]
  ext x
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨(widePullbackIsoOpensRange f g u hu).hom w, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨(widePullbackIsoOpensRange f g u hu).inv w, ?_⟩⟩
  · have h := widePullbackIsoOpensRange_hom_ι f g u hu
    simpa only [Scheme.Hom.comp_apply] using (congrArg (fun k ↦ k w) h).trans hw
  · have h := widePullbackIsoOpensRange_inv_map f g u hu
    simpa only [Scheme.Hom.comp_apply] using (congrArg (fun k ↦ k w) h).trans hw

end OpenImmersion

end TauCeti.AlgebraicGeometry
