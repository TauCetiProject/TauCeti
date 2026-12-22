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
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.Fibers.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Over
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import TauCeti.RingTheory.Length

/-!
# Base change for pushforward and pullback of algebraic cycles

Consider a cartesian square of schemes locally of finite type over a field `k`, with
`g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and `g : Y' ⟶ Y`. If `g` is quasi-compact and `f`
has pure relative dimension, then `g'_* (f'^* β) = f^* (g_* β)` for every algebraic cycle `β` on
`Y'` (`AlgebraicGeometry.AlgebraicCycle.map_height_pullback_of_isPullback`). For `f` flat and `g`
proper this is [Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG). The pullback of
cycles is defined by the multiplicities of the fibres, so on cycles neither the flatness of `f` nor
the properness of `g` is needed.

The coefficients at a point `x` of `X` are compared one point `y'` of `Y'` over `f x` at a time.
Multiplicities are computed in the fibres, where the base change `f'⁻¹(y') ⟶ f⁻¹(g y')` is flat, so
`m_{f'}` is the product of `m_f` and the multiplicity of this map. If `κ(y')` is finite over
`κ(g y')`, the map is finite flat of rank `[κ(y') : κ(g y')]`, and the rank is the sum over the
points of a fibre of the multiplicities times the residue degrees. If not, no point over `x` and
`y'` that is generic in its fibre has a finite residue field extension over `x`, by the dimension
formula.

## Main results

* `AlgebraicCycle.pullbackMultiplicity_fiberToSpecResidueField`: the
  multiplicity is computed in the fibre.
* `AlgebraicCycle.finsum_mem_pullbackMultiplicity_mul_residueDegree`: the rank of
  a finite flat morphism at `y` is `Σ_x m_f(x) [κ(x) : κ(y)]` over the points `x` of the fibre.
* `AlgebraicCycle.pullbackMultiplicity_fiberι_of_isPullback`: multiplicities
  under base change.
* `AlgebraicCycle.finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback`:
  the sum over the points `x'` over `x` and `y'` of `m_{f'}(x') [κ(x') : κ(x)]` is
  `m_f(x) [κ(y') : κ(g y')]`.
* `AlgebraicCycle.map_height_pullback_of_isPullback`: pushforward commutes with
  pullback in cartesian squares.
-/

public section

open CategoryTheory Limits TopologicalSpace IsLocalRing TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable {X Y : Scheme.{u}}

/-- For a scheme over a field, the multiplicity at a generic point of an irreducible component is
the length of the local ring. -/
lemma pullbackMultiplicity_of_field {K : Type u} [Field K] (p : X ⟶ Spec (.of K)) {x : X}
    (hx : p.IsFiberGenericPoint x) :
    pullbackMultiplicity p x = (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x)).toNat := by
  rw [pullbackMultiplicity_of_isFiberGenericPoint p hx,
    IsLocalRing.isField_iff_maximalIdeal_eq.mp (isField_stalk_spec_of_field _), Ideal.map_bot,
    (Submodule.quotEquivOfEqBot _ rfl).length_eq]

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
  -- The map `s` of spectra of fields has multiplicity one.
  have hs (t) : pullbackMultiplicity s t = 1 := by
    refine (pullbackMultiplicity_of_field (K := Y.residueField (g y')) s
      (s.isFiberGenericPoint_of_injective
        (fun a b _ ↦ Subsingleton.elim (α := PrimeSpectrum _) a b) t)).trans ?_
    have : IsSimpleOrder (Ideal ((Spec (Y'.residueField y')).presheaf.stalk t)) :=
      Ring.isField_iff_isSimpleOrder_ideal.mp (isField_stalk_spec_of_field t)
    have : IsSimpleModule ((Spec (Y'.residueField y')).presheaf.stalk t)
        ((Spec (Y'.residueField y')).presheaf.stalk t) := (isSimpleModule_iff _ _).mpr this
    rw [Module.length_eq_one, ENat.toNat_one]
  have h := pullbackMultiplicity_comp (H.toCommSq.fiberBaseChangeMap y')
    (f.fiberToSpecResidueField (g y')) w
  rw [H'.w, pullbackMultiplicity_comp, hs, one_mul] at h
  rw [← pullbackMultiplicity_fiberToSpecResidueField, h,
    pullbackMultiplicity_fiberToSpecResidueField]

/-- **The rank is computed on points.** The rank at `y` of a finite flat morphism is the sum over
the points `x` of the fibre over `y` of the multiplicities of the fibre at `x` weighted by the
residue degrees `[κ(x) : κ(y)]`. -/
theorem finsum_mem_pullbackMultiplicity_mul_residueDegree (f : X ⟶ Y) [IsFinite f] [Flat f]
    (y : Y) :
    ∑ᶠ x ∈ f ⁻¹' {y}, pullbackMultiplicity f x * f.residueDegree x = f.finrank y := by
  let p : f.fiber y ⟶ Spec (.of (Y.residueField y)) := f.fiberToSpecResidueField y
  have : IsFinite p :=
    inferInstanceAs (IsFinite (Limits.pullback.snd f (Y.fromSpecResidueField y)))
  have h := f.finrank_pullback_snd (Y.fromSpecResidueField y) (closedPoint (Y.residueField y))
  replace h := h.trans (congrArg f.finrank (Y.fromSpecResidueField_apply y _))
  rw [← h, ← f.range_fiberι, finsum_mem_range (f.fiberι y).isEmbedding.injective]
  refine Eq.trans ?_ (@Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length
    (Y.residueField y) _ _ p this _).symm
  refine finsum_congr fun z ↦ ?_
  rw [← pullbackMultiplicity_fiberToSpecResidueField, mul_comm]
  congr 1
  · exact (Scheme.Hom.residueDegree_eq_of_comp_eq (f.fiber_fac y).symm z).symm
  · exact pullbackMultiplicity_of_field _ (p.isFiberGenericPoint_of_isFinite z)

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
  have hset : g' ⁻¹' {f.fiberι (g y') z} ∩ f' ⁻¹' {y'} = f'.fiberι y' '' (h ⁻¹' {z}) := by
    have hcomp (w : f'.fiber y') : g' (f'.fiberι y' w) = f.fiberι (g y') (h w) :=
      congr($(H.toCommSq.fiberBaseChangeMap_comp_fiberι y') w).symm
    ext x'
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
    · obtain ⟨w, rfl⟩ : x' ∈ Set.range (f'.fiberι y') := f'.range_fiberι y' ▸ h2
      exact ⟨w, (f.fiberι (g y')).isEmbedding.injective ((hcomp w).symm.trans h1), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(hcomp w).trans (congrArg _ hw), ?_⟩
      rw [← f'.range_fiberι]
      exact Set.mem_range_self w
  rw [hset, finsum_mem_image (f'.fiberι y').isEmbedding.injective.injOn]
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

/-- If `x'` is generic in its fibre under `f'` and the residue field of `x'` is finite over that of
`g' x'`, then the residue field of `f' x'` is finite over that of its image in `Y`, for a base
change `f'` along `g` of a morphism `f` of pure relative dimension over a field `k`. -/
theorem residueDegree_ne_zero_of_isPullback (k : Type u) [Field k] {X' Y' : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [X'.Over (Spec (.of k))]
    [Y'.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [LocallyOfFiniteType (X' ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y' ↘ Spec (.of k))]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] [f'.IsOver (Spec (.of k))] [g'.IsOver (Spec (.of k))]
    (H : IsPullback g' f' f g) (n : ℕ) [PureRelativeDimension n f] {x' : X'}
    (hm : pullbackMultiplicity f' x' ≠ 0) (hd : g'.residueDegree x' ≠ 0) :
    g.residueDegree (f' x') ≠ 0 := by
  have := f.locallyOfFiniteType_of_isOver (Spec (.of k))
  have := g.locallyOfFiniteType_of_isOver (Spec (.of k))
  have : PureRelativeDimension n f' := .of_isPullback H
  have hx' := isFiberGenericPoint_of_pullbackMultiplicity_ne_zero f' hm
  have hx : f.IsFiberGenericPoint (g' x') := by
    refine isFiberGenericPoint_of_pullbackMultiplicity_ne_zero f fun h0 ↦ hm ?_
    have h := pullbackMultiplicity_fiberι_of_isPullback H (f' x') (f'.asFiber x')
    have hz : f.fiberι (g (f' x')) (H.toCommSq.fiberBaseChangeMap (f' x') (f'.asFiber x')) =
        g' x' :=
      congr($(H.toCommSq.fiberBaseChangeMap_comp_fiberι (f' x')) (f'.asFiber x')).trans
        (congrArg g' (f'.fiberι_asFiber x'))
    rwa [hz, f'.fiberι_asFiber, h0, zero_mul] at h
  have h1 := height_eq_height_add_of_isFiberGenericPoint k f n hx
  rw [height_apply_eq_height_of_residueDegree_ne_zero k g' hd,
    height_eq_height_add_of_isFiberGenericPoint k f' n hx',
    show f (g' x') = g (f' x') from congr($(H.w) x')] at h1
  have h2 := (WithTop.add_right_inj (ENat.natCast_ne_top n)).mp h1
  rw [height_eq_height_add_height_asFiber k g] at h2
  have hfin : Order.height (g (f' x')) ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]
    exact ENat.natCast_ne_top _
  have h3 : Order.height (g.asFiber (f' x')) = 0 :=
    (WithTop.add_left_inj hfin).mp (h2.trans (add_zero _).symm)
  have hc : IsClosed {g.asFiber (f' x')} := by
    refine isClosed_of_closure_subset fun w hw ↦ ?_
    have hle : w ≤ g.asFiber (f' x') := specializes_iff_mem_closure.mpr hw
    exact (Scheme.le_iff_specializes.mp (Order.height_eq_zero.mp h3 hle)).antisymm
      (Scheme.le_iff_specializes.mp hle) |>.eq
  have : LocallyOfFiniteType (g.fiberToSpecResidueField (g (f' x'))) :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd g _))
  have := (g.fiberToSpecResidueField (g (f' x'))).residueDegree_ne_zero_of_isClosed hc
  rwa [Scheme.Hom.residueDegree_eq_of_comp_eq (g.fiber_fac (g (f' x'))).symm, g.fiberι_asFiber]
    at this

/-- Regroup a finite sum over `S` by the values of `φ` in `T`, when `φ` maps `S` to `T`. -/
private lemma finsum_mem_eq_finsum_mem_inter_preimage {α β M : Type*} [AddCommMonoid M]
    (φ : α → β) {S : Set α} {T : Set β} (hST : S ⊆ φ ⁻¹' T) {F : α → M}
    (hF : (S ∩ Function.support F).Finite) :
    ∑ᶠ a ∈ S, F a = ∑ᶠ b ∈ T, ∑ᶠ a ∈ S ∩ φ ⁻¹' {b}, F a := by
  have h := TauCeti.finsum_mem_fiberwise φ T (S.indicator F) (by
    rw [Set.support_indicator]
    exact hF.subset Set.inter_subset_right)
  simp only [finsum_mem_def, Set.indicator_indicator, Set.inter_eq_right.mpr hST] at h ⊢
  simp only [← h, Set.inter_comm]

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
`f : X ⟶ Y` along `g : Y' ⟶ Y` and `f` of pure relative dimension, let `f x = g y'`. The sum over
the points `x'` over `x` and `y'` of the multiplicities `m_{f'}(x')` weighted by `[κ(x') : κ(x)]` is
`m_f(x) [κ(y') : κ(g y')]`. If `κ(y')` is infinite over `κ(g y')`, both sides vanish. -/
theorem finsum_mem_pullbackMultiplicity_mul_residueDegree_of_pureRelativeDimension
    (H : IsPullback g' f' f g) (n : ℕ) [PureRelativeDimension n f] {x : X} {y' : Y'}
    (hxy : f x = g y') :
    ∑ᶠ x' ∈ g' ⁻¹' {x} ∩ f' ⁻¹' {y'}, pullbackMultiplicity f' x' * g'.residueDegree x' =
      pullbackMultiplicity f x * g.residueDegree y' := by
  by_cases hy' : g.residueDegree y' = 0
  · rw [hy', mul_zero]
    refine finsum_mem_eq_zero_of_forall_eq_zero ?_
    rintro x' ⟨-, rfl⟩
    by_contra h0
    exact residueDegree_ne_zero_of_isPullback k H n (left_ne_zero_of_mul h0)
      (right_ne_zero_of_mul h0) hy'
  · exact finsum_mem_pullbackMultiplicity_mul_residueDegree_of_isPullback H hxy hy'

/-- **Pushforward of cycles commutes with pullback.** For a cartesian square of schemes locally of
finite type over a field `k`, with `f' : X' ⟶ Y'` the base change of `f : X ⟶ Y` along a
quasi-compact `g : Y' ⟶ Y` and `f` of pure relative dimension `n`, `g'_* (f'^* β) = f^* (g_* β)` for
every cycle `β` on `Y'`. For `f` flat and `g` proper this is
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG). -/
theorem map_height_pullback_of_isPullback {R : Type*} [Semiring R] [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] [QuasiCompact g] [QuasiCompact g'] (H : IsPullback g' f' f g) (n : ℕ)
    [PureRelativeDimension n f] (β : AlgebraicCycle Y' R) :
    map g' Order.height Order.height (pullback f' β) =
      pullback f (map g Order.height Order.height β) := by
  ext x
  rw [map_height_apply k, pullback_apply, map_height_apply k]
  set F : X' → R := fun x' ↦ pullback f' β x' * (g'.residueDegree x' : R)
  have hfin : (g' ⁻¹' {x} ∩ Function.support F).Finite :=
    (finite_preimage_singleton_inter_support g' (pullback f' β) x).subset
      (Set.inter_subset_inter_right _ (Function.support_mul_subset_left _ _))
  -- Group the points over `x` by their image in `Y'`.
  have h1 := finsum_mem_eq_finsum_mem_inter_preimage f' (S := g' ⁻¹' {x}) (T := g ⁻¹' {f x})
    (fun x' hx' ↦ (congr($(H.w) x')).symm.trans (congrArg f hx')) hfin
  have hfin' : (g ⁻¹' {f x} ∩ Function.support fun y' ↦ β y' * (g.residueDegree y' : R)).Finite :=
    (finite_preimage_singleton_inter_support g β (f x)).subset
      (Set.inter_subset_inter_right _ (Function.support_mul_subset_left _ _))
  rw [h1, ← AddMonoidHom.mulRight_apply, AddMonoidHom.map_finsum_mem' _ hfin']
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
    finsum_mem_pullbackMultiplicity_mul_residueDegree_of_pureRelativeDimension k H n hy'.symm]
  rw [AddMonoidHom.mulRight_apply, mul_assoc, ← Nat.cast_mul, mul_comm (g.residueDegree y')]
  rfl

end map

end AlgebraicGeometry.AlgebraicCycle
