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

Over an arbitrary point `y`, the local ring of the fibre at a point over `x` is the quotient of
`𝒪_{X,x}` by `m_y 𝒪_{X,x}` (`AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fiberι`).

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
* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_fiberι`: the kernel of `𝒪_{X,x} ⟶ 𝒪_{f⁻¹(y),z}` is
  `m_y 𝒪_{X,x}`.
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

section StalkKernel

/-- The local ring of the spectrum of a field is a field. -/
theorem _root_.AlgebraicGeometry.isField_stalk_spec_of_field {K : Type u} [Field K]
    (s : Spec (.of K)) : IsField ((Spec (.of K)).presheaf.stalk s) := by
  refine isField_stalk_of_closure_mem_irreducibleComponents _ s ?_
  have h : closure {s} = Set.univ :=
    Set.eq_univ_of_forall fun t ↦ subset_closure (Subsingleton.elim (α := PrimeSpectrum K) t s)
  rw [h, irreducibleComponents_eq_singleton]
  exact Set.mem_singleton _

/-- The embedding of the fibre over `y` kills the maximal ideal of `𝒪_{Y,y}`, since the fibre lives
over the residue field. -/
private lemma map_maximalIdeal_le_ker_stalkMap_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    (maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map (f.stalkMap (f.fiberι y z)).hom ≤
      RingHom.ker ((f.fiberι y).stalkMap z).hom := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
  rw [Ideal.mem_comap, RingHom.mem_ker]
  let φ : Y.presheaf.stalk (f (f.fiberι y z)) ⟶
      (Spec (Y.residueField y)).presheaf.stalk (f.fiberToSpecResidueField y z) :=
    (Y.presheaf.stalkCongr (.of_eq congr($(f.fiber_fac y) z))).hom ≫
    (Y.fromSpecResidueField y).stalkMap (f.fiberToSpecResidueField y z)
  have h : f.stalkMap (f.fiberι y z) ≫ (f.fiberι y).stalkMap z =
      φ ≫ (f.fiberToSpecResidueField y).stalkMap z :=
    (Scheme.Hom.stalkMap_comp _ _ z).symm.trans <|
      (Scheme.Hom.stalkMap_congr_hom _ _ (f.fiber_fac y) z).trans <|
        (congrArg (_ ≫ ·) (Scheme.Hom.stalkMap_comp _ _ z)).trans (Category.assoc _ _ _).symm
  refine (congr($(h).hom a)).trans ?_
  refine (congrArg ((f.fiberToSpecResidueField y).stalkMap z).hom ?_).trans (map_zero _)
  -- The first map is a local homomorphism to a field.
  refine by_contra fun h0 ↦ (IsLocalRing.mem_maximalIdeal a).mp ha ?_
  have h2 := (Y.fromSpecResidueField y).prop (f.fiberToSpecResidueField y z)
  have : IsLocalHom φ.hom :=
    @CommRingCat.isLocalHom_comp _ _ _ _ _ h2 (isLocalHom_of_iso _)
  obtain ⟨b, hb⟩ := (isField_stalk_spec_of_field _).mul_inv_cancel h0
  exact (isUnit_map_iff φ.hom a).mp (.of_mul_eq_one b hb)

/-- **Local rings of a fibre.** The local ring of the fibre `f⁻¹(y)` at a point `z` over `x` is the
quotient of `𝒪_{X,x}` by the ideal generated by the maximal ideal of `𝒪_{Y,y}`: the kernel of the
surjection `𝒪_{X,x} ⟶ 𝒪_{f⁻¹(y),z}` is `m_y 𝒪_{X,x}`. -/
theorem ker_stalkMap_fiberι (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    RingHom.ker ((f.fiberι y).stalkMap z).hom =
      (maximalIdeal (Y.presheaf.stalk (f (f.fiberι y z)))).map
        (f.stalkMap (f.fiberι y z)).hom := by
  set w := f.fiberι y z
  have hy : f w = y :=
    show w ∈ f ⁻¹' {y} from f.range_fiberι y ▸ Set.mem_range_self z
  set I := (maximalIdeal (Y.presheaf.stalk (f w))).map (f.stalkMap w).hom
  refine le_antisymm ?_ (map_maximalIdeal_le_ker_stalkMap_fiberι f y z)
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
  intro a ha
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (congr($(ht).hom a)).symm.trans (by simp [RingHom.mem_ker.mp ha])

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
