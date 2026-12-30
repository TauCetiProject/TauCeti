/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.Fibers.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Fibers.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.RingTheory.Length

/-!
# Base change for pushforward and pullback of algebraic cycles

Consider a cartesian square of schemes, with `g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and
`g : Y' ⟶ Y`, where `Y` is locally of finite type over a field and `f` and `g` are locally of finite
type. If `g` is quasi-compact, then `g'_* (f'^* β) = f^* (g_* β)` for every algebraic cycle `β` on
`Y'` (`AlgebraicGeometry.AlgebraicCycle.map_height_pullback_of_isPullback`). For `f` flat of
constant relative dimension and `g` proper this is
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG). The pullback of cycles is
defined by the multiplicities of the fibres, so on cycles no condition on the fibres of `f` is
needed, and neither are the flatness of `f` and the properness of `g`.

The coefficients at a point `x` of `X` are compared one point `y'` of `Y'` over `f x` at a time.
Multiplicities are computed in the fibres, where the base change `f'⁻¹(y') ⟶ f⁻¹(g y')` is flat, so
`m_{f'}` is the product of `m_f` and the multiplicity of this map. If `κ(y')` is finite over
`κ(g y')`, the map is finite flat of rank `[κ(y') : κ(g y')]`, and the rank is the sum over the
points of a fibre of the multiplicities times the residue degrees. If not, no point over `x` and
`y'` that is generic in its fibre has a finite residue field extension over `x`, by the dimension
formula and the invariance of the local dimension of the fibres under field extensions.

## Main results

* `AlgebraicCycle.pullbackMultiplicity_fiberToSpecResidueField`: the
  multiplicity is computed in the fibre.
* `AlgebraicCycle.finsum_mem_pullbackMultiplicity_mul_residueDegree`: the rank of
  a finite flat morphism at `y` is `Σ_x m_f(x) [κ(x) : κ(y)]` over the points `x` of the fibre.
* `AlgebraicCycle.pullbackMultiplicity_fiberι_of_isPullback`: multiplicities
  under base change.
* `AlgebraicCycle.finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback`:
  if `κ(y')` is finite over `κ(g y')`, the sum over the points `x'` over `x` and `y'` of
  `m_{f'}(x') [κ(x') : κ(x)]` is `m_f(x) [κ(y') : κ(g y')]`.
* `AlgebraicCycle.finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback_of_isOver`:
  the same identity without the finiteness condition, for schemes locally of finite type over a
  field.
* `AlgebraicCycle.map_height_pullback_of_isPullback`: pushforward commutes with
  pullback in cartesian squares.
* `AlgebraicCycle.map_height_pullback_apply_of_isFinite` and
  `AlgebraicCycle.map_height_pullback_of_finrank_eq`: pullback followed by pushforward along a
  finite flat morphism multiplies the coefficients by the rank. This needs no base field.
-/

public section

open CategoryTheory Limits TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X Y : Scheme.{u}}

/-- **The multiplicity is computed in the fibre.** -/
lemma pullbackMultiplicity_fiberToSpecResidueField (f : X ⟶ Y) (y : Y) (z : f.fiber y) :
    pullbackMultiplicity (f.fiberToSpecResidueField y) z =
      pullbackMultiplicity f (f.fiberι y z) := by
  by_cases hz : (f.fiberToSpecResidueField y).IsFiberGenericPoint z
  · refine (pullbackMultiplicity_of_field (K := Y.residueField y) _ hz).trans ?_
    rw [pullbackMultiplicity_of_isFiberGenericPoint f
      ((f.isFiberGenericPoint_fiberToSpecResidueField_iff y z).mp hz)]
    congr 1
    let _ := ((f.fiberι y).stalkMap z).hom.toAlgebra
    have hs : Function.Surjective ((f.fiberι y).stalkMap z).hom :=
      (f.fiberι y).stalkMap_surjective z
    let e := AlgEquiv.ofCommutes (R := X.presheaf.stalk (f.fiberι y z))
      (e := RingHom.quotientKerEquivOfSurjective hs) (by simp [RingHom.algebraMap_toAlgebra])
    rw [← Module.length_eq_of_surjective (S := X.presheaf.stalk (f.fiberι y z)) hs,
      ← e.toLinearEquiv.length_eq,
      (Submodule.quotEquivOfEq _ _ (f.ker_stalkMap_fiberι y z)).length_eq]
  · rw [pullbackMultiplicity_of_not_isFiberGenericPoint _ hz,
      pullbackMultiplicity_of_not_isFiberGenericPoint _
        (mt (f.isFiberGenericPoint_fiberToSpecResidueField_iff y z).mpr hz)]

/-- **Multiplicities under base change.** In a cartesian square with `f' : X' ⟶ Y'` the base change
of `f : X ⟶ Y` along `g : Y' ⟶ Y`, the multiplicity of `f'` at a point `w` of the fibre over `y'`
is the multiplicity of `f` at its image in the fibre over `g y'` times the multiplicity at `w` of
the flat map between the two fibres. -/
theorem pullbackMultiplicity_fiberι_of_isPullback {X' Y' : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (H : IsPullback g' f' f g) (y' : Y')
    (w : f'.fiber y') :
    pullbackMultiplicity f' (f'.fiberι y' w) =
      pullbackMultiplicity f (f.fiberι (g y') (H.toCommSq.fiberBaseChangeMap y' w)) *
        pullbackMultiplicity (H.toCommSq.fiberBaseChangeMap y') w := by
  let s := Spec.map (g.residueFieldMap y')
  have H' : IsPullback (H.toCommSq.fiberBaseChangeMap y') (f'.fiberToSpecResidueField y')
    (f.fiberToSpecResidueField (g y')) s := H.isPullback_fiberBaseChangeMap y'
  have : Flat (H.toCommSq.fiberBaseChangeMap y') :=
    MorphismProperty.of_isPullback H'.flip (inferInstance : Flat s)
  have h := pullbackMultiplicity_comp (H.toCommSq.fiberBaseChangeMap y')
    (f.fiberToSpecResidueField (g y')) w
  rw [H'.w, pullbackMultiplicity_comp, pullbackMultiplicity_SpecMap_eq_one
    (K := Y.residueField (g y')) (L := Y'.residueField y'), one_mul] at h
  rw [← pullbackMultiplicity_fiberToSpecResidueField, h,
    pullbackMultiplicity_fiberToSpecResidueField]

/-- **The rank is computed on points.** The rank at `y` of a finite flat morphism is the sum over
the points `x` of the fibre over `y` of the multiplicities of the fibre at `x` weighted by the
residue degrees `[κ(x) : κ(y)]`. -/
theorem finsum_mem_pullbackMultiplicity_mul_residueDegree (f : X ⟶ Y) [IsFinite f] [Flat f]
    (y : Y) :
    ∑ᶠ x ∈ f ⁻¹' {y}, pullbackMultiplicity f x * f.residueDegree x = f.finrank y := by
  let p : f.fiber y ⟶ Spec (.of (Y.residueField y)) := f.fiberToSpecResidueField y
  have h := f.finrank_pullback_snd (Y.fromSpecResidueField y) (closedPoint (Y.residueField y))
  replace h := h.trans (congrArg f.finrank (Y.fromSpecResidueField_apply y _))
  rw [← h, ← f.range_fiberι, finsum_mem_range (f.fiberι y).isEmbedding.injective]
  refine Eq.trans ?_ (Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length
    (K := Y.residueField y) p _).symm
  refine finsum_congr fun z ↦ ?_
  rw [← pullbackMultiplicity_fiberToSpecResidueField, mul_comm]
  congr 1
  · exact (Scheme.Hom.residueDegree_eq_of_comp_eq (f.fiber_fac y).symm z).symm
  · exact pullbackMultiplicity_of_field _ (p.isFiberGenericPoint_of_locallyQuasiFinite z)

/-- **Multiplicities and residue degrees under base change.** In a cartesian square with
`f' : X' ⟶ Y'` the base change of `f : X ⟶ Y` along `g : Y' ⟶ Y`, and `g' : X' ⟶ X`, let `y'` be
a point of `Y'` with finite residue field extension over `y = g y'`. For `x` in the fibre of `f`
over `y`, the sum over the points `x'` over `x` and `y'` of the multiplicities `m_{f'}(x')`
weighted by `[κ(x') : κ(x)]` is `m_f(x) [κ(y') : κ(y)]`. -/
theorem finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback {X' Y' : Scheme.{u}}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (H : IsPullback g' f' f g) {x : X}
    {y' : Y'} (hxy : f x = g y') (hy' : g.residueDegree y' ≠ 0) :
    ∑ᶠ x' ∈ g' ⁻¹' {x} ∩ f' ⁻¹' {y'}, pullbackMultiplicity f' x' * g'.residueDegree x' =
      pullbackMultiplicity f x * g.residueDegree y' := by
  let s := Spec.map (g.residueFieldMap y')
  let p := f.fiberToSpecResidueField (g y')
  let p' := f'.fiberToSpecResidueField y'
  let h := H.toCommSq.fiberBaseChangeMap y'
  have H' : IsPullback h p' p s := H.isPullback_fiberBaseChangeMap y'
  have hfin : (g.residueFieldMap y').hom.Finite := (g.residueDegree_ne_zero_iff y').mp hy'
  have : IsFinite s := (IsFinite.SpecMap_iff _).mpr hfin
  have : IsFinite h := MorphismProperty.of_isPullback H'.flip ‹_›
  have : Flat h := MorphismProperty.of_isPullback H'.flip (inferInstance : Flat s)
  obtain ⟨z, rfl⟩ : x ∈ Set.range (f.fiberι (g y')) := by
    rw [f.range_fiberι]
    exact hxy
  -- The points over `x` and `y'` are the points over `z` of the base change of fibres.
  rw [← H.toCommSq.image_fiberι_preimage_fiberBaseChangeMap y' z,
    finsum_mem_image (f'.fiberι y').isEmbedding.injective.injOn]
  have hterm : ∀ w ∈ h ⁻¹' {z},
      pullbackMultiplicity f' (f'.fiberι y' w) * g'.residueDegree (f'.fiberι y' w) =
        pullbackMultiplicity f (f.fiberι (g y') z) *
          (pullbackMultiplicity h w * h.residueDegree w) := by
    intro w hw
    rw [pullbackMultiplicity_fiberι_of_isPullback H,
      show H.toCommSq.fiberBaseChangeMap y' w = z from hw, mul_assoc,
      Scheme.Hom.residueDegree_eq_of_comp_eq (H.toCommSq.fiberBaseChangeMap_comp_fiberι y') w]
  have hrank : h.finrank z = g.residueDegree y' := by
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ H'.flip z,
      Scheme.Hom.finrank_SpecMap_eq_finrank hfin (Flat.SpecMap_iff.mp inferInstance)]
    let _ := (g.residueFieldMap y').hom.toAlgebra
    exact congrFun (Module.rankAtStalk_eq_finrank_of_free (R := Y.residueField (g y'))
      (M := Y'.residueField y')) _
  rw [finsum_mem_congr rfl hterm, ← mul_finsum_mem,
    finsum_mem_pullbackMultiplicity_mul_residueDegree, hrank]

open TauCeti in
/-- On a scheme locally of finite type over a field, the local dimension at a generic point is the
dimension of its closure. -/
private lemma topologicalKrullDimAt_eq_height {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] {x : X} (hx : p.IsFiberGenericPoint x) :
    topologicalKrullDimAt X x = Order.height x := by
  let _ : X.Over (Spec (.of K)) := ⟨p⟩
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := ‹LocallyOfFiniteType p›
  have h0 : Order.coheight x = 0 := Order.coheight_eq_zero.mpr fun z hz ↦
    ((p.isFiberGenericPoint_iff_forall_specializes x).mp hx z (Subsingleton.elim _ _)
      (Scheme.le_iff_specializes.mp hz)).le
  rw [topologicalKrullDimAt_eq_ringKrullDim_stalk_add_topologicalKrullDim_closure K,
    ringKrullDim_stalk_eq_coheight, h0, ← height_eq_topologicalKrullDim_closure_singleton]
  exact zero_add _

/-- For a base change `h : V' ⟶ V` along an extension of fields of a scheme `V` locally of finite
type, the closures of a generic point `w` of `V'` and of its image have the same dimension if this
image is generic. -/
private lemma height_eq_height_of_isPullback_of_field {K L : Type u} [Field K] [Field L]
    {V V' : Scheme.{u}} {h : V' ⟶ V} {p' : V' ⟶ Spec (.of L)} {p : V ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] {φ : CommRingCat.of K ⟶ .of L} (H : IsPullback h p' p (Spec.map φ))
    {w : V'} (hw' : p'.IsFiberGenericPoint w) (hw : p.IsFiberGenericPoint (h w)) :
    Order.height w = Order.height (h w) := by
  let _ := φ.hom.toAlgebra
  have : LocallyOfFiniteType p' := MorphismProperty.of_isPullback H ‹_›
  have hd := IsPullback.topologicalKrullDimAt_eq_of_field (K := K) (L := L) H w
  rw [topologicalKrullDimAt_eq_height p' hw', topologicalKrullDimAt_eq_height p hw] at hd
  exact_mod_cast hd

/-- If `x'` has nonzero multiplicity under `f'`, so that it is generic in its fibre, and the
residue field of `x'` is finite over that of `g' x'`, then the residue field of `f' x'` is finite
over that of its image in `Y`, for a base change `f'` along `g` of a morphism `f` over a field
`k`. -/
theorem residueDegree_ne_zero_of_isPullback (k : Type u) [Field k] {X' Y' : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [X'.Over (Spec (.of k))]
    [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))]
    (H : IsPullback g' f' f g) {x' : X'} (hm : pullbackMultiplicity f' x' ≠ 0)
    (hd : g'.residueDegree x' ≠ 0) : g.residueDegree (f' x') ≠ 0 := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := f'.locallyOfFiniteType_of_isOver (Spec (.of k))
  let y' := f' x'
  let p : f.fiber (g y') ⟶ Spec (.of (Y.residueField (g y'))) := f.fiberToSpecResidueField (g y')
  let p' := f'.fiberToSpecResidueField y'
  have : LocallyOfFiniteType p := inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  let w' : f'.fiber y' := f'.asFiber x'
  let w : f.fiber (g y') := H.toCommSq.fiberBaseChangeMap y' w'
  have hw : f.fiberι (g y') w = g' x' :=
    (H.toCommSq.fiberι_fiberBaseChangeMap_apply y' w').trans (congrArg g' (f'.fiberι_asFiber x'))
  -- Both points are generic in the fibres, so the closures of `w` and `w'` in the fibres have the
  -- same dimension, because local dimensions do not change under field extensions.
  have hgen' : p'.IsFiberGenericPoint w' :=
    (f'.isFiberGenericPoint_fiberToSpecResidueField_iff y' w').mpr <|
      isFiberGenericPoint_of_pullbackMultiplicity_ne_zero f' (by rwa [f'.fiberι_asFiber])
  have hgen : p.IsFiberGenericPoint w := by
    refine (f.isFiberGenericPoint_fiberToSpecResidueField_iff (g y') w).mpr <|
      isFiberGenericPoint_of_pullbackMultiplicity_ne_zero f fun h0 ↦ hm ?_
    have h := pullbackMultiplicity_fiberι_of_isPullback H y' w'
    rwa [f'.fiberι_asFiber, h0, zero_mul] at h
  have hdim : Order.height w' = Order.height w :=
    height_eq_height_of_isPullback_of_field (p := p) (H.isPullback_fiberBaseChangeMap y') hgen' hgen
  have h1 := height_fiberι_eq_height_add_height k f w
  rw [hw, height_apply_eq_height_of_residueDegree_ne_zero k g' hd,
    height_eq_height_add_height_asFiber k f' x', hdim] at h1
  have hne : Order.height w ≠ ⊤ := by
    let _ : (f.fiber (g y')).Over (Spec (.of (Y.residueField (g y')))) := ⟨p⟩
    have : LocallyOfFiniteType (f.fiber (g y') ↘ Spec (.of (Y.residueField (g y')))) :=
      inferInstanceAs (LocallyOfFiniteType p)
    exact height_ne_top (Y.residueField (g y')) w
  have h2 := (WithTop.add_right_inj hne).mp h1
  have := g.locallyOfFiniteType_of_isOver (Spec (.of k))
  rw [height_eq_height_add_height_asFiber k g] at h2
  have h3 : Order.height (g.asFiber y') = 0 :=
    (WithTop.add_left_inj (height_ne_top k _)).mp (h2.trans (add_zero _).symm)
  have := (g.fiberToSpecResidueField (g y')).residueDegree_ne_zero_of_isClosed
    (Scheme.height_eq_zero_iff_isClosed_singleton.mp h3)
  rwa [Scheme.Hom.residueDegree_eq_of_comp_eq (g.fiber_fac (g y')).symm, g.fiberι_asFiber] at this

section map

variable (k : Type u) [Field k] {X' Y' : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [X'.Over (Spec (.of k))]
  [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
  {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [f.IsOver (Spec (.of k))]
  [g.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))]

include k

/-- **Multiplicities and residue degrees under base change, over a field.** In a cartesian square
of schemes locally of finite type over a field `k`, with `f' : X' ⟶ Y'` the base change of
`f : X ⟶ Y` along `g : Y' ⟶ Y`, let `f x = g y'`. The sum over
the points `x'` over `x` and `y'` of the multiplicities `m_{f'}(x')` weighted by `[κ(x') : κ(x)]` is
`m_f(x) [κ(y') : κ(g y')]`. If `κ(y')` is infinite over `κ(g y')`, both sides vanish. -/
theorem finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback_of_isOver
    (H : IsPullback g' f' f g) {x : X} {y' : Y'} (hxy : f x = g y') :
    ∑ᶠ x' ∈ g' ⁻¹' {x} ∩ f' ⁻¹' {y'}, pullbackMultiplicity f' x' * g'.residueDegree x' =
      pullbackMultiplicity f x * g.residueDegree y' := by
  by_cases hy' : g.residueDegree y' = 0
  · rw [hy', mul_zero]
    refine finsum_mem_eq_zero_of_forall_eq_zero ?_
    rintro x' ⟨-, rfl⟩
    by_contra h0
    exact residueDegree_ne_zero_of_isPullback k H (left_ne_zero_of_mul h0)
      (right_ne_zero_of_mul h0) hy'
  · exact finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback H hxy hy'

/-- The base change theorem `map_height_pullback_of_isPullback` for a square of schemes and
morphisms over `k`. -/
private theorem map_height_pullback_of_isPullback_of_isOver {R : Type*} [Semiring R]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [QuasiCompact g] [QuasiCompact g']
    (H : IsPullback g' f' f g) (β : AlgebraicCycle Y' R) :
    map g' Order.height Order.height (pullback f' β) =
      pullback f (map g Order.height Order.height β) := by
  ext x
  rw [map_height_apply k, pullback_apply, map_height_apply k]
  set F : X' → R := fun x' ↦ pullback f' β x' * (g'.residueDegree x' : R)
  have hfin : (g' ⁻¹' {x} ∩ Function.support F).Finite :=
    (finite_preimage_singleton_inter_support g' (pullback f' β) x).subset
      (Set.inter_subset_inter_right _ (Function.support_mul_subset_left _ _))
  -- Group the points over `x` by their image in `Y'`.
  have h1 := TauCeti.finsum_mem_fiberwise_of_mapsTo (g := f') (s := g' ⁻¹' {x})
    (t := g ⁻¹' {f x}) (fun x' hx' ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx' ⊢
      rw [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply, hx']) hfin
  have hfin' : (g ⁻¹' {f x} ∩ Function.support fun y' ↦ β y' * (g.residueDegree y' : R)).Finite :=
    (finite_preimage_singleton_inter_support g β (f x)).subset
      (Set.inter_subset_inter_right _ (Function.support_mul_subset_left _ _))
  rw [← h1, ← AddMonoidHom.mulRight_apply, AddMonoidHom.map_finsum_mem' _ hfin']
  refine finsum_mem_congr rfl fun y' hy' ↦ ?_
  classical
  -- Only finitely many points over `x` and `y'` contribute.
  have hfin'' : (g' ⁻¹' {x} ∩ f' ⁻¹' {y'} ∩ Function.support fun x' ↦
      pullbackMultiplicity f' x' * g'.residueDegree x').Finite := by
    refine (finite_preimage_singleton_inter_support g'
      (pullback f' (Function.locallyFinsuppWithin.single y' (1 : ℕ))) x).subset ?_
    rintro x' ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rw [Function.mem_support, pullback_apply, Function.locallyFinsuppWithin.single_apply,
      ite_eq_left (show f' x' = y' from h2), one_mul]
    exact left_ne_zero_of_mul h3
  have h3 : ∀ x' ∈ g' ⁻¹' {x} ∩ f' ⁻¹' {y'}, F x' =
      ((AddMonoidHom.mulLeft (β y')).comp (Nat.castAddMonoidHom R))
        (pullbackMultiplicity f' x' * g'.residueDegree x') := by
    rintro x' ⟨-, rfl⟩
    simp [F, mul_assoc]
  rw [finsum_mem_congr rfl h3, ← AddMonoidHom.map_finsum_mem' _ hfin'',
    finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback_of_isOver k H hy'.symm]
  simp [mul_assoc, Nat.cast_comm (pullbackMultiplicity f x)]

end map

/-- **Pushforward of cycles commutes with pullback.** For a cartesian square of schemes, with
`f' : X' ⟶ Y'` the base change of `f : X ⟶ Y` along a quasi-compact `g : Y' ⟶ Y`, let `Y` be locally
of finite type over a field `k` and let `f` and `g` be locally of finite type. Then
`g'_* (f'^* β) = f^* (g_* β)` for every cycle `β` on `Y'`. For `f` flat of constant relative
dimension and `g` proper this is
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG). -/
theorem map_height_pullback_of_isPullback (k : Type u) [Field k] {X' Y' : Scheme.{u}}
    [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] {g' : X' ⟶ X} {f' : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} [LocallyOfFiniteType f] [LocallyOfFiniteType g] {R : Type*}
    [Semiring R] [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [QuasiCompact g]
    [QuasiCompact g'] (H : IsPullback g' f' f g) (β : AlgebraicCycle Y' R) :
    map g' Order.height Order.height (pullback f' β) =
      pullback f (map g Order.height Order.height β) := by
  have : LocallyOfFiniteType f' := MorphismProperty.of_isPullback H ‹_›
  -- Use the structures over `k` induced from `Y`, for which all four morphisms are over `k`.
  refine f.induced_over (Spec (.of k)) ?_
  intro _ _ _
  refine g.induced_over (Spec (.of k)) ?_
  intro _ _ _
  refine f'.induced_over (Spec (.of k)) ?_
  intro _ _ _
  have : g'.IsOver (Spec (.of k)) := ⟨by
    rw [← comp_over f, H.w_assoc, comp_over g, comp_over f']⟩
  exact map_height_pullback_of_isPullback_of_isOver k H β

/-- **Pullback followed by pushforward along a finite flat morphism** multiplies the coefficient at
`y` by the rank of `f` at `y`. -/
theorem map_height_pullback_apply_of_isFinite {R : Type*} [Semiring R] [IsLocallyNoetherian X]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (α : AlgebraicCycle Y R) (y : Y) :
    map f Order.height Order.height (pullback f α) y = α y * f.finrank y := by
  -- Finite morphisms preserve the dimensions of the closures of points.
  have hh (x : X) : Order.height x = Order.height (f x) :=
    (Order.height_le_height_apply_of_strictMono _ f.strictMono x).antisymm
      (f.isClosedMap.specializingMap.height_apply_le_height x)
  have hfin : (f ⁻¹' {y}).Finite := f.finite_preimage_singleton y
  rw [← finsum_mem_pullbackMultiplicity_mul_residueDegree f y, ← Nat.coe_castAddMonoidHom,
    AddMonoidHom.map_finsum_mem _ _ hfin, ← AddMonoidHom.coe_mulLeft,
    AddMonoidHom.map_finsum_mem _ _ hfin]
  simp only [map, Function.locallyFinsupp.map_apply]
  refine finsum_mem_congr rfl fun x hx ↦ ?_
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
  simp [mapCoeff, (hh x).trans (congrArg _ hx), hx, mul_assoc]

/-- **Pullback followed by pushforward along a finite flat morphism of constant degree `d`** is
multiplication by `d`. -/
theorem map_height_pullback_of_finrank_eq {R : Type*} [Semiring R] [IsLocallyNoetherian X]
    (f : X ⟶ Y) [IsFinite f] [Flat f] {d : ℕ} (hd : ∀ y, f.finrank y = d)
    (α : AlgebraicCycle Y R) :
    map f Order.height Order.height (pullback f α) = d • α := by
  ext y
  rw [map_height_pullback_apply_of_isFinite, hd, ← nsmul_eq_mul',
    Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply]

end AlgebraicGeometry.AlgebraicCycle
