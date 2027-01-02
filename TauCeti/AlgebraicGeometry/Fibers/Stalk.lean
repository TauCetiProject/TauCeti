/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Mono
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Fibers.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Field

/-!
# Local rings of fibres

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

Over an arbitrary point `y` of `Y`, the local ring of the fibre at a point over `x` is the quotient
of `𝒪_{X,x}` by `m_y 𝒪_{X,x}` (`AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fiberι`).

The generic fibre is used to compute pushforwards of cycles along morphisms with positive
dimensional fibres ([Stacks, Section 42.20](https://stacks.math.columbia.edu/tag/02S0);
Fulton, *Intersection Theory*, proof of Proposition 1.4(a)).

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_fiberι`: the embedding of the fibre over a point
  with a field as local ring induces isomorphisms of local rings.
* `AlgebraicGeometry.Scheme.Hom.flat_fiberι`: the embedding of such a fibre is flat, for instance
  that of the generic fibre over an integral scheme
  (`AlgebraicGeometry.Scheme.Hom.flat_fiberι_genericPoint`).
* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fiberι`: the kernel of `𝒪_{X,x} ⟶ 𝒪_{f⁻¹(y),z}` is
  `m_y 𝒪_{X,x}`; if `𝒪_{f⁻¹(y),z}` is a field, this is the maximal ideal of `𝒪_{X,x}`
  (`AlgebraicGeometry.Scheme.Hom.map_maximalIdeal_stalkMap_eq`).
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
  have hx₀ : f x₀ = y := f.apply_fiberι y x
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

/-- If the local ring of `Y` at `y` is a field, the embedding of the fibre over `y` is flat. -/
theorem flat_fiberι (f : X ⟶ Y) {y : Y} (hy : IsField (Y.presheaf.stalk y)) : Flat (f.fiberι y) :=
  .of_stalkMap _ fun x ↦
    have := f.isIso_stalkMap_fiberι hy x
    .of_bijective (ConcreteCategory.bijective_of_isIso _)

/-- The embedding of the fibre over the generic point of an integral scheme is flat. -/
instance flat_fiberι_genericPoint [IsIntegral Y] (f : X ⟶ Y) :
    Flat (f.fiberι (genericPoint Y)) :=
  f.flat_fiberι (Field.toIsField Y.functionField)

section StalkKernel

/-- The embedding of the fibre over `y` kills the maximal ideal of `𝒪_{Y,y}`, since the fibre lives
over the residue field. -/
private lemma map_maximalIdeal_le_ker_stalkMap_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    (maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map (f.stalkMap (f.fiberι y z)).hom ≤
      RingHom.ker ((f.fiberι y).stalkMap z).hom := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  rw [Ideal.mem_comap, RingHom.mem_ker]
  have hz : f (f.fiberι y z) = Y.fromSpecResidueField y (f.fiberToSpecResidueField y z) := by
    rw [← Scheme.Hom.comp_apply, f.fiber_fac, Scheme.Hom.comp_apply]
  let φ : Y.presheaf.stalk (f (f.fiberι y z)) ⟶
      (Spec (Y.residueField y)).presheaf.stalk (f.fiberToSpecResidueField y z) :=
    (Y.presheaf.stalkCongr (.of_eq hz)).hom ≫
    (Y.fromSpecResidueField y).stalkMap (f.fiberToSpecResidueField y z)
  have h : f.stalkMap (f.fiberι y z) ≫ (f.fiberι y).stalkMap z =
      φ ≫ (f.fiberToSpecResidueField y).stalkMap z :=
    (Scheme.Hom.stalkMap_comp _ _ z).symm.trans <|
      (Scheme.Hom.stalkMap_congr_hom _ _ (f.fiber_fac y) z).trans <|
        (congrArg (_ ≫ ·) (Scheme.Hom.stalkMap_comp _ _ z)).trans (Category.assoc _ _ _).symm
  rw [← CommRingCat.comp_apply, h, CommRingCat.comp_apply]
  refine (congrArg ((f.fiberToSpecResidueField y).stalkMap z).hom ?_).trans (map_zero _)
  -- The first map is a local homomorphism to a field.
  refine by_contra fun h0 ↦ (IsLocalRing.mem_maximalIdeal a).mp ha ?_
  have : IsLocalHom φ.hom := CommRingCat.isLocalHom_comp _ _
  obtain ⟨b, hb⟩ := (Spec.isField_stalk _).mul_inv_cancel h0
  exact (isUnit_map_iff φ.hom a).mp (.of_mul_eq_one b hb)

/-- The quotient map `𝒪_{X,x} ⟶ 𝒪_{X,x} ⧸ m_y 𝒪_{X,x}` factors through the map
`𝒪_{X,x} ⟶ 𝒪_{f⁻¹(y),z}` of local rings of the embedding of the fibre, at a point `z` over `x`:
`Spec (𝒪_{X,x} ⧸ m_y 𝒪_{X,x}) ⟶ X` factors through the fibre and sends the closed point to `z`. -/
private lemma exists_stalkMap_fiberι_comp_eq_mk (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    ∃ t : (f.fiber y).presheaf.stalk z ⟶ .of (X.presheaf.stalk (f.fiberι y z) ⧸
        (maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map (f.stalkMap (f.fiberι y z)).hom),
      (f.fiberι y).stalkMap z ≫ t = CommRingCat.ofHom (Ideal.Quotient.mk
        ((maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map
          (f.stalkMap (f.fiberι y z)).hom)) := by
  set w := f.fiberι y z
  have hy : f w = y := f.apply_fiberι y z
  set I := (maximalIdeal (Y.presheaf.stalk (f w))).map (f.stalkMap w).hom
  -- `Spec (𝒪_{X, w} ⧸ I) ⟶ X` factors through the fibre, since `𝒪_{Y, f w} ⟶ 𝒪_{X, w} ⧸ I`
  -- factors through the residue field.
  let q : X.presheaf.stalk w ⟶ .of (X.presheaf.stalk w ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I)
  let r : Y.residueField (f w) ⟶ .of (X.presheaf.stalk w ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.lift (maximalIdeal (Y.presheaf.stalk (f w)))
      (f.stalkMap w ≫ q).hom fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_map_of_mem _ ha))
  have hr : Y.residue (f w) ≫ r = f.stalkMap w ≫ q := by
    ext a
    -- `Y.residue` is by definition the quotient map by the maximal ideal, and `Ideal.Quotient.lift`
    -- composed with the quotient map is definitionally the map that was lifted.
    rfl
  have : Nontrivial (X.presheaf.stalk w ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top _).ne
  have : IsLocalRing (X.presheaf.stalk w ⧸ I) :=
    .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let ψ : Spec (.of (X.presheaf.stalk w ⧸ I)) ⟶ f.fiber y :=
    pullback.lift (Spec.map q ≫ X.fromSpecStalk w)
      (Spec.map ((Y.residueFieldCongr hy.symm).hom ≫ r)) (by
        rw [Spec.map_comp, Category.assoc, Category.assoc,
          Scheme.residueFieldCongr_fromSpecResidueField, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
          Scheme.fromSpecResidueField, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hr])
  have hψ : ψ ≫ f.fiberι y = Spec.map q ≫ X.fromSpecStalk w := pullback.lift_fst _ _ _
  -- The closed point goes to `z`, so this factors through `Spec 𝒪_{f⁻¹(y), z}`.
  have hz : ψ (closedPoint _) = z := by
    refine (f.fiberι y).isEmbedding.injective <|
      (Scheme.Hom.comp_apply ψ (f.fiberι y) _).symm.trans ?_
    rw [hψ]
    refine (Scheme.Hom.comp_apply _ _ _).trans ?_
    have : IsLocalHom q.hom := .of_surjective _ Ideal.Quotient.mk_surjective
    have hq : Spec.map q (closedPoint _) = closedPoint (X.presheaf.stalk w) :=
      comap_closedPoint q.hom
    exact (congrArg _ hq).trans Scheme.fromSpecStalk_closedPoint
  let t : (f.fiber y).presheaf.stalk z ⟶ .of (X.presheaf.stalk w ⧸ I) :=
    (f.fiber y).presheaf.stalkSpecializes (specializes_of_eq hz) ≫ Scheme.stalkClosedPointTo ψ
  have ht : (f.fiberι y).stalkMap z ≫ t = q := by
    refine Spec.map_injective ?_
    rw [← cancel_mono (X.fromSpecStalk w), ← hψ, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkMap_fromSpecStalk, Spec.map_comp, Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk_assoc]
  exact ⟨t, ht⟩

/-- **Local rings of a fibre.** The local ring of the fibre `f⁻¹(y)` at a point `z` over `x` is the
quotient of `𝒪_{X,x}` by the ideal generated by the maximal ideal of `𝒪_{Y,y}`: the kernel of the
surjection `𝒪_{X,x} ⟶ 𝒪_{f⁻¹(y),z}` is `m_y 𝒪_{X,x}`. -/
theorem ker_stalkMap_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    RingHom.ker ((f.fiberι y).stalkMap z).hom =
      (maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map
        (f.stalkMap (f.fiberι y z)).hom := by
  refine le_antisymm (fun a ha ↦ ?_) (map_maximalIdeal_le_ker_stalkMap_fiberι f y z)
  -- The quotient map by `m_y 𝒪_{X,x}` factors through `𝒪_{X,x} ⟶ 𝒪_{f⁻¹(y),z}`.
  obtain ⟨t, ht⟩ := exists_stalkMap_fiberι_comp_eq_mk f y z
  have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ht) a
  rw [CommRingCat.hom_comp, RingHom.comp_apply, RingHom.mem_ker.mp ha, map_zero,
    CommRingCat.hom_ofHom] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm

/-- If the local ring of the fibre `f⁻¹(y)` at a point `z` over `x` is a field, for instance if `z`
is the generic point of an integral fibre, the maximal ideal of `𝒪_{X,x}` is generated by that of
`𝒪_{Y,y}`. -/
theorem map_maximalIdeal_stalkMap_eq (f : X ⟶ Y) (y : Y) (z : f.fiber y)
    (hz : IsField ((f.fiber y).presheaf.stalk z)) :
    (maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map (f.stalkMap (f.fiberι y z)).hom =
      maximalIdeal (X.presheaf.stalk (f.fiberι y z)) := by
  rw [← f.ker_stalkMap_fiberι y z]
  let := hz.toField
  exact eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _
    ((f.fiberι y).stalkMap_surjective z))

end StalkKernel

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
