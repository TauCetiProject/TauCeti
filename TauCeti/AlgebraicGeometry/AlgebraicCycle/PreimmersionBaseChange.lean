/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback
import Mathlib.AlgebraicGeometry.PullbackCarrier
import TauCeti.AlgebraicGeometry.Fibers.BaseChange
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.RingTheory.Length

/-!
# Pullback of cycles and base change along preimmersions

Consider a cartesian square of schemes, with `g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and
a preimmersion `g : Y' ⟶ Y`, for instance a closed immersion or the inclusion of a point. The fibre
of `f'` over a point `y'` is the fibre of `f` over `g y'`, so the multiplicities which define the
pullback of cycles agree, `m_{f'}(x') = m_f(g' x')`. For `g` a closed immersion the pushforward
only relabels the coefficients, so pullback commutes with it, `g'_* (f'^* β) = f^* (g_* β)`. This
is the case of closed immersions of Fulton, *Intersection Theory*, Proposition 1.7, and
[Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG).

No flatness or base field is needed. The comparison of multiplicities needs no finiteness either;
the comparison of cycles assumes `X` and `X'` locally Noetherian, so that the pullback of cycles is
defined.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_isPullback`: multiplicities under base
  change along a preimmersion.
* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_mul_eq_of_isPullback` and
  `AlgebraicGeometry.AlgebraicCycle.pullback_pullback_of_isPullback`: in an arbitrary cartesian
  square, the pullbacks of cycles along the two ways round agree.
* `AlgebraicGeometry.AlgebraicCycle.map_height_pullback_of_isClosedImmersion`: pullback commutes
  with pushforward along closed immersions.
* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_eq_one_of_isReduced_fiber`: the
  multiplicity at a generic point of a reduced fibre is one, by base change to the fibre.
* `AlgebraicGeometry.AlgebraicCycle.pullback_single_of_isFiberGenericPoint`: hence the pullback of
  the cycle `[y]` is `[v]`, for `v` the generic point of an integral fibre over `y`.
* `AlgebraicGeometry.AlgebraicCycle.pullback_single_eq_single_genericPoint`: in particular, for
  an integral scheme `X` over a field `K`, the pullback of the point cycle `[pt]` of `Spec K` is
  the fundamental cycle `[X]`.
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

namespace AlgebraicCycle

/-- **Multiplicities under base change along a preimmersion.** The fibres of the base change `f'`
of `f` along a preimmersion `g` are fibres of `f`, so `m_{f'}(x') = m_f(g' x')`. -/
theorem pullbackMultiplicity_of_isPullback [IsPreimmersion g] (H : IsPullback g' f' f g)
    (x' : X') : pullbackMultiplicity f' x' = pullbackMultiplicity f (g' x') := by
  have : IsPreimmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  by_cases hx : f'.IsFiberGenericPoint x'
  swap
  · rw [pullbackMultiplicity_of_not_isFiberGenericPoint _ hx,
      pullbackMultiplicity_of_not_isFiberGenericPoint _
        (mt (Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H x').mpr hx)]
  rw [pullbackMultiplicity_of_isFiberGenericPoint _ hx,
    pullbackMultiplicity_of_isFiberGenericPoint _
      ((Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H x').mp hx)]
  congr 1
  set J := (maximalIdeal (Y.presheaf.stalk (f (g' x')))).map (f.stalkMap (g' x')).hom
  set σ := (g'.stalkMap x').hom
  have hσ : Function.Surjective σ := g'.stalkMap_surjective x'
  -- The ideal of the fibre of `f'` is the image of that of `f`.
  have hmap : (maximalIdeal (Y'.presheaf.stalk (f' x'))).map (f'.stalkMap x').hom = J.map σ := by
    rw [← Scheme.Hom.map_maximalIdeal_stalkMap_comp, ← map_maximalIdeal_of_surjective _
      (g.stalkMap_surjective (f' x')), ← Scheme.Hom.map_maximalIdeal_stalkMap_comp, H.w]
  have hker : RingHom.ker σ ≤ J :=
    Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback H x'
  have hlen := Ideal.length_quotient_map_of_surjective J hσ
  -- The length formula is stated for a `RingHomClass`, so it mentions `σ` coerced to a ring
  -- homomorphism, which is `σ` itself by definition.
  rw [show RingHomClass.toRingHom σ = σ from rfl, sup_eq_left.mpr hker] at hlen
  rw [hmap, hlen]

/-- **Multiplicities in a cartesian square.** In a cartesian square with `f' : X' ⟶ Y'` the base
change of `f : X ⟶ Y` along `g : Y' ⟶ Y`, and `g' : X' ⟶ X`, the products of the multiplicities
along the two ways round the square agree. No flatness is needed. -/
theorem pullbackMultiplicity_mul_eq_of_isPullback (H : IsPullback g' f' f g) (x' : X') :
    pullbackMultiplicity f (g' x') * pullbackMultiplicity g' x' =
      pullbackMultiplicity g (f' x') * pullbackMultiplicity f' x' := by
  -- The multiplicities do not change on restricting to the fibres over the point `f (g' x')`, and
  -- there `pullbackMultiplicity_comp` applies to both ways round the square.
  let s := Y.fromSpecResidueField (f (g' x'))
  have HA : IsPullback (pullback.fst f s) (pullback.snd f s) f s := .of_hasPullback f s
  have HB : IsPullback (pullback.fst g s) (pullback.snd g s) g s := .of_hasPullback g s
  -- Restrict the square to these fibres, starting with `g'`.
  let a := pullback.fst g' (pullback.fst f s)
  let p := pullback.snd g' (pullback.fst f s)
  have H₁ : IsPullback a p g' (pullback.fst f s) := .of_hasPullback _ _
  let q := HB.lift (a ≫ f') (p ≫ pullback.snd f s) (by
    rw [Category.assoc, ← H.w, Category.assoc, ← HA.w, H₁.w_assoc])
  have hq₁ : q ≫ pullback.fst g s = a ≫ f' := HB.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd g s = p ≫ pullback.snd f s := HB.lift_snd _ _ _
  have Hq : IsPullback q p (pullback.snd g s) (pullback.snd f s) :=
    IsPullback.of_right (by rw [hq₁, ← HA.w]; exact H₁.paste_horiz H.flip) hq₂ HB
  have H₂ : IsPullback a q f' (pullback.fst g s) :=
    IsPullback.of_right (by rw [H₁.w, HB.w]; exact Hq.flip.paste_horiz HA) hq₁.symm H
  -- `p` and `q` are base changes of morphisms to the spectrum of a field, so they are flat.
  have : Flat p := MorphismProperty.of_isPullback Hq inferInstance
  have : Flat q := MorphismProperty.of_isPullback Hq.flip inferInstance
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback HA (g' x') (IsLocalRing.closedPoint _)
    (Y.fromSpecResidueField_apply _ _).symm
  obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback H₁ x' z hz.symm
  have hp : pullback.fst f s (p w) = g' x' := by
    rw [← Scheme.Hom.comp_apply, ← H₁.w, Scheme.Hom.comp_apply, hw]
  have hq : pullback.fst g s (q w) = f' x' := by
    rw [← Scheme.Hom.comp_apply, hq₁, Scheme.Hom.comp_apply, hw]
  have h := congrArg (pullbackMultiplicity · w) hq₂
  simpa only [pullbackMultiplicity_comp, pullbackMultiplicity_of_isPullback HA,
    pullbackMultiplicity_of_isPullback HB, pullbackMultiplicity_of_isPullback H₁,
    pullbackMultiplicity_of_isPullback H₂, hp, hq, hw] using h.symm

/-- **Pullbacks of cycles in a cartesian square commute.** In a cartesian square with
`f' : X' ⟶ Y'` the base change of `f : X ⟶ Y` along `g : Y' ⟶ Y`, and `g' : X' ⟶ X`,
`g'^* (f^* α) = f'^* (g^* α)` for every cycle `α` on `Y`. For `f` and `g` flat both sides are the
pullback along the diagonal of the square; no flatness is needed for them to agree. -/
theorem pullback_pullback_of_isPullback {R : Type*} [Semiring R] [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] [IsLocallyNoetherian Y'] (H : IsPullback g' f' f g)
    (α : AlgebraicCycle Y R) : pullback g' (pullback f α) = pullback f' (pullback g α) := by
  ext x'
  simp only [pullback_apply, mul_assoc, ← Nat.cast_mul,
    pullbackMultiplicity_mul_eq_of_isPullback H, ← Scheme.Hom.comp_apply, H.w]

/-- **Pullback of cycles commutes with pushforward along closed immersions.** In a cartesian
square with `g : Y' ⟶ Y` a closed immersion, `g'_* (f'^* β) = f^* (g_* β)` for every cycle `β`
on `Y'`. This is the case of closed immersions, without flatness, of Fulton, *Intersection Theory*,
Proposition 1.7, and [Stacks, Lemma 42.15.1](https://stacks.math.columbia.edu/tag/02RG). -/
theorem map_height_pullback_of_isClosedImmersion {R : Type*} [Semiring R]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsClosedImmersion g] [QuasiCompact g']
    (H : IsPullback g' f' f g) (β : AlgebraicCycle Y' R) :
    map g' Order.height Order.height (pullback f' β) =
      pullback f (map g Order.height Order.height β) := by
  have : IsClosedImmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  ext x
  rw [pullback_apply]
  by_cases hx : x ∈ Set.range g'
  · obtain ⟨x', rfl⟩ := hx
    have hw : f (g' x') = g (f' x') := by
      rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
    rw [map_height_apply_of_isClosedImmersion, pullback_apply, hw,
      map_height_apply_of_isClosedImmersion, pullbackMultiplicity_of_isPullback H]
  · rw [map_apply_eq_zero_of_notMem_range _ _ _ _ hx, map_apply_eq_zero_of_notMem_range, zero_mul]
    rintro ⟨y', hy'⟩
    obtain ⟨x', rfl, -⟩ := Scheme.exists_preimage_of_isPullback H x y' hy'.symm
    exact hx ⟨x', rfl⟩

/-- The multiplicity of the pullback of cycles at a generic point of a reduced fibre is one. -/
theorem pullbackMultiplicity_eq_one_of_isReduced_fiber
    {E X : Scheme.{u}} (p : E ⟶ X) {v : E} [IsReduced (p.fiber (p v))]
    (hv : p.IsFiberGenericPoint v) : pullbackMultiplicity p v = 1 := by
  let q := p.fiberToSpecResidueField (p v)
  have H : IsPullback (p.fiberι (p v)) q p (X.fromSpecResidueField (p v)) := .of_hasPullback _ _
  have hm := pullbackMultiplicity_of_isPullback H (p.asFiber v)
  rw [p.fiberι_asFiber] at hm
  have hq : q.IsFiberGenericPoint (p.asFiber v) :=
    (Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H _).mpr (by rwa [p.fiberι_asFiber])
  rw [← hm, pullbackMultiplicity_of_isFiberGenericPoint _ hq]
  -- The local ring of the reduced fibre at its generic point `v` is a field.
  have hF : IsField ((p.fiber (p v)).presheaf.stalk (p.asFiber v)) :=
    isField_stalk_of_closure_mem_irreducibleComponents _ _
      ((p.isFiberGenericPoint_iff_asFiber_mem_genericPoints v).mp hv)
  let _ := hF.toField
  have hI : (maximalIdeal ((Spec (X.residueField (p v))).presheaf.stalk
      (q (p.asFiber v)))).map (q.stalkMap (p.asFiber v)).hom = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (map_maximalIdeal_lt_top _).ne
  rw [hI, (Submodule.quotEquivOfEqBot _ rfl).length_eq, Module.length_eq_one, ENat.toNat_one]

/-- For `v` the generic point of an integral fibre of `p`, the pullback of `c [p v]` is `c [v]`. -/
theorem pullback_single_of_isFiberGenericPoint {R : Type*} [Semiring R] {E X : Scheme.{u}}
    [IsLocallyNoetherian E] [DecidableEq E] [DecidableEq X] (p : E ⟶ X) {v : E}
    [IsIntegral (p.fiber (p v))] (hv : p.IsFiberGenericPoint v) (c : R) :
    pullback p (Function.locallyFinsuppWithin.single (p v) c) =
      Function.locallyFinsuppWithin.single v c := by
  ext w
  rw [pullback_apply, Function.locallyFinsuppWithin.single_apply,
    Function.locallyFinsuppWithin.single_apply]
  by_cases hwv : w = v
  · subst hwv
    simp [pullbackMultiplicity_eq_one_of_isReduced_fiber p hv]
  rw [ite_eq_right hwv]
  by_cases hpw : p w = p v
  swap
  · rw [ite_eq_right hpw, zero_mul]
  rw [pullbackMultiplicity_of_not_isFiberGenericPoint, Nat.cast_zero, mul_zero]
  -- The irreducible fibre over `p v` has only one generic point.
  exact fun hw ↦ hwv <|
    (hw.eq_fiberι_genericPoint hpw).trans (hv.eq_fiberι_genericPoint rfl).symm

/-- **The pullback of the point cycle is the fundamental cycle.** For an integral scheme `X` over a
field `K`, the pullback of `c [y]`, for the point `y` of `Spec K`, is `c [X]`, where `[X]` is the
cycle of the generic point of `X`. -/
theorem pullback_single_eq_single_genericPoint {R : Type*} [Semiring R] {K : Type u} [Field K]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [DecidableEq X]
    [DecidableEq (Spec (.of K))] (p : X ⟶ Spec (.of K)) (y : Spec (.of K)) (c : R) :
    pullback p (Function.locallyFinsuppWithin.single y c) =
      Function.locallyFinsuppWithin.single (genericPoint X) c := by
  obtain rfl : p (genericPoint X) = y := Subsingleton.elim _ _
  -- The fibre over the point of `Spec K` is all of `X`, as `Spec κ(y) ⟶ Spec K` is an isomorphism.
  have : IsIntegral (p.fiber (p (genericPoint X))) :=
    IsIntegral.of_isIso (inv (p.fiberι (p (genericPoint X))))
  refine pullback_single_of_isFiberGenericPoint p ?_ c
  exact (p.isFiberGenericPoint_iff_forall_specializes _).mpr fun _ _ hz ↦
    (hz.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq

end AlgebraicCycle

end AlgebraicGeometry
