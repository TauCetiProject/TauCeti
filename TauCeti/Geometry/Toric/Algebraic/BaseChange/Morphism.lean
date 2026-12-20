/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan
public import TauCeti.Geometry.Toric.Algebraic.Fan.LeastCone
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over

/-!
# Morphisms of toric schemes over arbitrary commutative rings

Let `f : FanHom Φ Ψ` be a morphism of finite fans, given by a lattice homomorphism `f.latticeMap`
whose real-linear extension carries each cone of `Φ` into a cone of `Ψ`. For any commutative ring
`R`, each affine chart `Spec R[P_σ]` maps into the chart `Spec R[P_τ]` of the least cone `τ` of
`Ψ` containing the image of `σ`, through restriction of characters `R[P_τ] → R[P_σ]`. These
chart morphisms are compatible with face inclusions, so they glue to a morphism of `Spec R`-schemes

`f.schemeMap R : Φ.finiteFanScheme R ⟶ Ψ.finiteFanScheme R`.

This construction is functorial in `f` (preserving identities and compositions), commutes with
arbitrary coefficient ring changes `R → S`, and is locally of finite type over every commutative
ring `R`. The construction uses the cone chart maps from
`TauCeti.Geometry.Toric.Algebraic.BaseChange.AffineChart`.

## Main definitions and results

* `TauCeti.Toric.FanHom.affineChartMap` and `TauCeti.Toric.FanHom.schemeMap`: the chart
  morphism to the least target cone and the glued morphism of toric schemes over `Spec R`.
* `TauCeti.Toric.FanHom.affineChartι_comp_schemeMap_of_mapsTo`: chartwise description for
  any target cone containing the image of `σ`.
* `TauCeti.Toric.FanHom.schemeMap_id`, `TauCeti.Toric.FanHom.schemeMap_comp`,
  and `TauCeti.Toric.FanHom.finiteFanSchemeMap_comp_schemeMap`: functoriality and
  compatibility with arbitrary coefficient change.
* `TauCeti.Toric.FanHom.locallyOfFiniteType_schemeMap`: local finite type.

The affine maps generalize the complex-coefficient constructions of
`TauCeti/Geometry/Toric/Algebraic/AffineScheme.lean` and
`TauCeti/Geometry/Toric/Algebraic/FaceLocalization.lean`. The construction by gluing
generalizes `TauCeti/Geometry/Toric/Algebraic/Fan/Scheme.lean` to arbitrary commutative rings.
## References

* W. Fulton, *Introduction to Toric Varieties*, §1.4 and §2.4.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, Theorem 3.3.4.
* K.-W. Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, §6.1.2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits AddMonoidAlgebra
open scoped AlgebraMonoidAlgebra

namespace TauCeti.Toric

/-! ### Morphisms of toric schemes induced by fan morphisms -/

namespace FanHom

universe u

variable {N N' N'' : Type u} {V V' V'' : Type*}
  [AddCommGroup N] [AddCommGroup N'] [AddCommGroup N'']
  [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V'']
  [Module ℝ V] [Module ℝ V'] [Module ℝ V'']
  {i : N →+ V} {i' : N' →+ V'} {i'' : N'' →+ V''}
  {Φ : Fan i} {Ψ : Fan i'} {Ω : Fan i''}

/-- The affine chart map induced by a fan morphism `f : FanHom Φ Ψ` from the chart of `σ` over `R`
to the chart of the least target cone containing `f(σ)`. -/
noncomputable def affineChartMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] (σ : Φ.cones) :
    affineChart R Φ.lattice σ ⟶
      affineChart R Ψ.lattice (f.leastCone σ.property) :=
  coneChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
    (f.mapsTo_leastCone σ.property)
theorem affineChartMap_def (f : FanHom Φ Ψ) (R : Type u) [CommRing R] (σ : Φ.cones) :
    f.affineChartMap R σ =
      coneChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice
        (f.mapsTo_leastCone σ.property) := (rfl)


/-- The chart maps induced by a fan morphism commute with face inclusions. -/
@[reassoc (attr := simp)]
theorem faceAffineChartMap_comp_affineChartMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    {τ σ : Φ.cones} (h : τ.val.IsFaceOf σ.val) :
    faceAffineChartMap R Φ.lattice h ≫ f.affineChartMap R σ =
      f.affineChartMap R τ ≫ faceAffineChartMap R Ψ.lattice
        (f.leastCone_isFaceOf (τ := τ.val) (σ := σ.val) σ.property h) := by
  unfold affineChartMap
  rw [faceAffineChartMap_eq_coneChartMap, faceAffineChartMap_eq_coneChartMap,
    coneChartMap_comp, coneChartMap_comp]
  simp only [AddMonoidHom.comp_id, AddMonoidHom.id_comp, LinearMap.comp_id, LinearMap.id_comp]

private theorem schemeMap_compat (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    {τ σ : Φ.cones} (h : τ ≤ σ) :
    faceAffineChartMap R Φ.lattice (Φ.isFaceOf_of_le σ.property τ.property h) ≫
        (f.affineChartMap R σ ≫
          Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩) =
      f.affineChartMap R τ ≫
        Ψ.affineChartι R ⟨f.leastCone τ.property, f.leastCone_mem τ.property⟩ := by
  have hface := f.leastCone_isFaceOf (τ := τ.val) (σ := σ.val) σ.property
    (Φ.isFaceOf_of_le σ.property τ.property h)
  have h1 := f.faceAffineChartMap_comp_affineChartMap_assoc R
    (Φ.isFaceOf_of_le σ.property τ.property h)
    (Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩)
  exact h1.trans (congrArg (f.affineChartMap R τ ≫ ·)
    (Ψ.faceAffineChartMap_comp_affineChartι R
      (τ := ⟨f.leastCone τ.property, f.leastCone_mem τ.property⟩)
      (σ := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩) hface))

/-- The morphism of toric schemes `Φ.finiteFanScheme R ⟶ Ψ.finiteFanScheme R` induced by a
morphism of finite fans `f : FanHom Φ Ψ`, obtained by gluing the chart maps. -/
noncomputable def schemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    Φ.finiteFanScheme R ⟶ Ψ.finiteFanScheme R :=
  Φ.finiteFanSchemeDesc R
    (fun σ ↦ f.affineChartMap R σ ≫
      Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩)
    (f.schemeMap_compat R)

/-- On each source chart, `f.schemeMap R` agrees with `f.affineChartMap R σ` followed by
the inclusion of the least target chart. -/
@[reassoc (attr := simp)]
theorem affineChartι_comp_schemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    (σ : Φ.cones) :
    Φ.affineChartι R σ ≫ f.schemeMap R =
      f.affineChartMap R σ ≫
        Ψ.affineChartι R ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩ :=
  Φ.affineChartι_finiteFanSchemeDesc R _ (f.schemeMap_compat R) σ

/-- If a target cone `τ` contains the image of `σ`, then on the chart of `σ` the morphism
`f.schemeMap R` is the cone chart map into the chart of `τ` followed by its inclusion. -/
theorem affineChartι_comp_schemeMap_of_mapsTo (f : FanHom Φ Ψ) (R : Type u) [CommRing R]
    (σ : Φ.cones) (τ : Ψ.cones) (hmaps : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V')) :
    Φ.affineChartι R σ ≫ f.schemeMap R =
      coneChartMap R Φ.lattice Ψ.lattice f.latticeMap f.realMap f.map_lattice hmaps ≫
        Ψ.affineChartι R τ := by
  have hface : (f.leastCone σ.property).IsFaceOf τ.val :=
    Ψ.isFaceOf_of_le τ.property (f.leastCone_mem σ.property)
      (f.leastCone_le σ.property τ.property hmaps.image_subset)
  have hcompat := Ψ.faceAffineChartMap_comp_affineChartι R
    (τ := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩) (σ := τ) hface
  rw [f.affineChartι_comp_schemeMap R σ, ← hcompat, affineChartMap,
    faceAffineChartMap_eq_coneChartMap, coneChartMap_comp_assoc]
  simp

/-- The morphism induced by a fan morphism lies over `Spec R`. -/
@[reassoc (attr := simp)]
theorem schemeMap_comp_finiteFanSchemeToSpec (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    f.schemeMap R ≫ Ψ.finiteFanSchemeToSpec R = Φ.finiteFanSchemeToSpec R := by
  refine Φ.finiteFanScheme_hom_ext R fun σ ↦ ?_
  rw [f.affineChartι_comp_schemeMap_assoc R σ,
    Ψ.affineChartι_finiteFanSchemeToSpec R, Φ.affineChartι_finiteFanSchemeToSpec R,
    affineChartMap, coneChartMap_comp_specMap_algebraMap]

/-- `f.schemeMap R` is a morphism over `Spec R`. -/
instance isOver_schemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    (f.schemeMap R).IsOver (Spec (.of R)) where
  comp_over := f.schemeMap_comp_finiteFanSchemeToSpec R

/-- The identity fan morphism induces the identity on toric schemes. -/
@[simp]
theorem schemeMap_id (Φ : Fan i) (R : Type u) [CommRing R] :
    (FanHom.id Φ).schemeMap R = 𝟙 (Φ.finiteFanScheme R) := by
  refine Φ.finiteFanScheme_hom_ext R fun σ ↦ ?_
  have hmaps : Set.MapsTo (FanHom.id Φ).realMap (σ.val : Set V) (σ.val : Set V) := by
    rw [id_realMap]; exact Set.mapsTo_id _
  rw [(FanHom.id Φ).affineChartι_comp_schemeMap_of_mapsTo R σ σ hmaps]
  simp

/-- Composition of fan morphisms induces composition of toric scheme morphisms. -/
@[simp]
theorem schemeMap_comp (g : FanHom Ψ Ω) (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    (g.comp f).schemeMap R = f.schemeMap R ≫ g.schemeMap R := by
  refine Φ.finiteFanScheme_hom_ext R fun σ ↦ ?_
  let τ : Ψ.cones := ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩
  let υ : Ω.cones := ⟨g.leastCone τ.property, g.leastCone_mem τ.property⟩
  have hmaps_f : Set.MapsTo f.realMap (σ.val : Set V) (τ.val : Set V') :=
    f.mapsTo_leastCone σ.property
  have hmaps_g : Set.MapsTo g.realMap (τ.val : Set V') (υ.val : Set V'') :=
    g.mapsTo_leastCone τ.property
  have hmaps_gf : Set.MapsTo (g.comp f).realMap (σ.val : Set V) (υ.val : Set V'') := by
    rw [comp_realMap]
    exact hmaps_g.comp hmaps_f
  rw [(g.comp f).affineChartι_comp_schemeMap_of_mapsTo R σ υ hmaps_gf,
    f.affineChartι_comp_schemeMap_assoc R σ,
    g.affineChartι_comp_schemeMap R τ]
  unfold affineChartMap
  rw [coneChartMap_comp_assoc]
  simp only [comp_latticeMap, comp_realMap, υ]

/-- The toric scheme morphism induced by a fan morphism commutes with arbitrary change of
coefficients `R → S`. -/
@[reassoc]
theorem finiteFanSchemeMap_comp_schemeMap (f : FanHom Φ Ψ)
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    Φ.finiteFanSchemeMap R S ≫ f.schemeMap R =
      f.schemeMap S ≫ Ψ.finiteFanSchemeMap R S := by
  refine Φ.finiteFanScheme_hom_ext S fun σ ↦ ?_
  rw [Φ.affineChartι_finiteFanSchemeMap_assoc R S σ,
    f.affineChartι_comp_schemeMap R σ,
    f.affineChartι_comp_schemeMap_assoc S σ,
    Ψ.affineChartι_finiteFanSchemeMap R S ⟨f.leastCone σ.property, f.leastCone_mem σ.property⟩,
    ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ Ψ.affineChartι R _) ?_
  rw [affineChartMap, affineChartMap]
  exact specAlgebraMap_affineChartRing_comp_coneChartMap R S Φ.lattice Ψ.lattice
    f.latticeMap f.realMap
      f.map_lattice _

/-- The toric scheme morphism induced by a fan morphism is locally of finite type. -/
instance locallyOfFiniteType_schemeMap (f : FanHom Φ Ψ) (R : Type u) [CommRing R] :
    LocallyOfFiniteType (f.schemeMap R) := by
  have : LocallyOfFiniteType (Φ.finiteFanScheme R ↘ Spec (.of R)) := by
    rw [Φ.finiteFanScheme_over R]
    infer_instance
  exact (f.schemeMap R).locallyOfFiniteType_of_isOver (Spec (.of R))

end FanHom

end TauCeti.Toric
