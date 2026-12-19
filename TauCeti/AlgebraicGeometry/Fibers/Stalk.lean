/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Mono
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Local rings of the fibre over a point with a field as local ring

Let `f : X ⟶ Y` be a morphism of schemes and `y` a point of `Y` whose local ring `𝒪_{Y,y}` is a
field, for instance the generic point of an integral scheme. Then `Spec κ(y) ⟶ Y` is the
canonical morphism `Spec 𝒪_{Y,y} ⟶ Y`, through which `Spec 𝒪_{X,x} ⟶ Y` factors for every point
`x` over `y`. Hence `Spec 𝒪_{X,x} ⟶ X` factors through the fibre `f⁻¹(y) ⟶ X`, and since that
embedding is a monomorphism, its map of local rings is an isomorphism
(`AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_fiberι`): the fibre over such a point has the local
rings of `X`.

For a dominant morphism of integral schemes, the fibre over the generic point of the target is
therefore integral (`AlgebraicGeometry.Scheme.Hom.isIntegral_fiber_genericPoint`): it is
irreducible, its points being the specializations of the generic point of `X` inside the fibre,
and it is reduced, its local rings being those of `X`. Its embedding into `X` is dominant.

This is the generic fibre used to compute pushforwards of cycles along morphisms with positive
dimensional fibres ([Stacks, Section 42.20](https://stacks.math.columbia.edu/tag/02S0);
Fulton, *Intersection Theory*, proof of Proposition 1.4(a)).

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_fiberι`: the embedding of the fibre over a point
  with a field as local ring induces isomorphisms of local rings.
* `AlgebraicGeometry.Scheme.Hom.isIntegral_fiber_genericPoint` and
  `AlgebraicGeometry.Scheme.Hom.isDominant_fiberι_genericPoint`: the fibre of a dominant morphism
  of integral schemes over the generic point is integral, and dominant over the source.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **Local rings of a fibre.** If the local ring of `Y` at `y` is a field, for instance at the
generic point of an integral scheme, the embedding of the fibre `f⁻¹(y) ⟶ X` induces
isomorphisms of local rings. -/
theorem isIso_stalkMap_fiberι (f : X ⟶ Y) {y : Y} (hy : IsField (Y.presheaf.stalk y))
    (x : f.fiber y) : IsIso ((f.fiberι y).stalkMap x) := by
  set x₀ := f.fiberι y x
  have hx₀ : f x₀ = y := by
    have h : x₀ ∈ f ⁻¹' {y} := f.range_fiberι y ▸ ⟨x, rfl⟩
    rwa [Set.mem_preimage, Set.mem_singleton_iff] at h
  -- As `𝒪_{Y,y} ⟶ κ(y)` is an isomorphism, `Spec 𝒪_{Y,y} ⟶ Y` factors through `Spec κ(y)`.
  have := isIso_residue_of_isField hy
  let e := Spec.map (inv (Y.residue y))
  have he : Y.fromSpecStalk y = e ≫ Y.fromSpecResidueField y := by
    rw [Scheme.fromSpecResidueField, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id,
      Spec.map_id, Category.id_comp]
  -- `Spec 𝒪_{X,x₀} ⟶ X ⟶ Y` factors through `Spec κ(y)`, hence lifts to the fibre.
  let a : Spec (X.presheaf.stalk x₀) ⟶ Spec (Y.residueField y) :=
    Spec.map (f.stalkMap x₀) ≫ Spec.map (Y.presheaf.stalkSpecializes (specializes_of_eq hx₀)) ≫ e
  have ha : X.fromSpecStalk x₀ ≫ f = a ≫ Y.fromSpecResidueField y := by
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      (specializes_of_eq hx₀), he]
    simp only [a, Category.assoc]
  let g : Spec (X.presheaf.stalk x₀) ⟶ f.fiber y := pullback.lift _ _ ha
  have hg : g ≫ f.fiberι y = X.fromSpecStalk x₀ := pullback.lift_fst _ _ _
  have hgx : g (closedPoint _) = x := by
    apply (f.fiberι y).isEmbedding.injective
    -- `closedPoint _` is a point of `Spec`, so `Scheme.Hom.comp_apply` is applied as a term.
    refine (Scheme.Hom.comp_apply g (f.fiberι y) _).symm.trans ?_
    rw [hg]
    exact Scheme.fromSpecStalk_closedPoint
  rw [← hgx]
  exact isIso_stalkMap_of_mono (f.fiberι y) g hg

/-- The embedding of the fibre over the generic point of an integral scheme induces
isomorphisms on local rings. -/
instance isIso_stalkMap_fiberι_genericPoint [IsIntegral Y] (f : X ⟶ Y)
    (x : f.fiber (genericPoint Y)) : IsIso ((f.fiberι (genericPoint Y)).stalkMap x) :=
  f.isIso_stalkMap_fiberι (Field.toIsField Y.functionField) x

section Generic

variable [IrreducibleSpace X] [IrreducibleSpace Y] (f : X ⟶ Y) [IsDominant f]

/-- The generic point of `X` lies in the fibre of a dominant morphism of irreducible schemes over
the generic point of the target. -/
lemma genericPoint_mem_range_fiberι :
    genericPoint X ∈ Set.range (f.fiberι (genericPoint Y)) := by
  rw [Scheme.Hom.range_fiberι]
  exact f.genericPoint_eq_of_isDominant

/-- The embedding of the fibre of a dominant morphism of irreducible schemes over the generic
point of the target is dominant: its image contains the generic point of the source. -/
instance isDominant_fiberι_genericPoint : IsDominant (f.fiberι (genericPoint Y)) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_spec X).def).mono <| Set.singleton_subset_iff.mpr <|
    genericPoint_mem_range_fiberι f⟩

omit [IrreducibleSpace X] [IrreducibleSpace Y] in
/-- The fibre of a dominant morphism of integral schemes over the generic point of the target is
integral: it is irreducible, with generic point the generic point of `X`, and it is reduced, its
local rings being those of `X`. -/
instance isIntegral_fiber_genericPoint [IsIntegral X] [IsIntegral Y] :
    IsIntegral (f.fiber (genericPoint Y)) := by
  set F := f.fiber (genericPoint Y)
  obtain ⟨ξ, hξ⟩ := genericPoint_mem_range_fiberι f
  have : Nonempty F := ⟨ξ⟩
  -- Every point of the fibre specializes from `ξ`, since the embedding is an embedding and every
  -- point of `X` specializes from the generic point.
  have hcl : closure ({ξ} : Set F) = Set.univ := by
    rw [(f.fiberι _).isEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton,
      hξ, (genericPoint_spec X).def, Set.preimage_univ]
  have hirr : IrreducibleSpace F :=
    (irreducibleSpace_def F).mpr (by
      rw [Set.top_eq_univ, ← hcl]
      exact isIrreducible_singleton.closure)
  have hred : IsReduced F := by
    have (x : F) : _root_.IsReduced (F.presheaf.stalk x) := by
      exact isReduced_of_injective _
        (asIso ((f.fiberι (genericPoint Y)).stalkMap x)).commRingCatIsoToRingEquiv.symm.injective
    exact isReduced_of_isReduced_stalk F
  exact isIntegral_of_irreducibleSpace_of_isReduced F

end Generic

end AlgebraicGeometry.Scheme.Hom
