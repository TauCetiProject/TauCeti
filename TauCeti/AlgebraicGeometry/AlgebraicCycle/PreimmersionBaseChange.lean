/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Pullback of cycles and base change along preimmersions

Consider a cartesian square of schemes, with `g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and
a preimmersion `g : Y' ⟶ Y`, for instance a closed immersion. The fibre of `f'` over a point `y'`
is the fibre of `f` over `g y'`, so the multiplicities which define the pullback of cycles agree,
`m_{f'}(x') = m_f(g' x')` (`AlgebraicCycle.pullbackMultiplicity_of_isPullback`). For `g` a closed
immersion the pushforward only relabels the coefficients, so pullback commutes with it,
`g'_* (f'^* β) = f^* (g_* β)` (`AlgebraicCycle.map_height_pullback_of_isClosedImmersion`). No
finiteness, flatness or base field is needed.

This is the form in which the generators `(i_W)_* div(r)` of rational equivalence, for `W` an
integral closed subscheme of `Y`, are pulled back to `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback`: the functions at
  `g' x'` which vanish on `X'` lie in the ideal of the fibre of `f`.
* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_isPullback`: multiplicities under base
  change along a preimmersion.
* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_eq_one_of_isIntegral_fiber`: the
  multiplicity at the generic point of an integral fibre is one, by base change to the fibre.
* `AlgebraicGeometry.AlgebraicCycle.map_height_pullback_of_isClosedImmersion`: pullback commutes
  with pushforward along closed immersions.
-/

public section

open CategoryTheory Limits TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry

variable {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

namespace Scheme.Hom

/-- A preimmersion lifts the inclusion of any point of its image. -/
private lemma exists_comp_eq_fromSpecResidueField (g : Y' ⟶ Y) [IsPreimmersion g] {y : Y}
    {y' : Y'} (h : g y' = y) :
    ∃ s : Spec (Y.residueField y) ⟶ Y', s ≫ g = Y.fromSpecResidueField y := by
  subst h
  have : IsIso (g.residueFieldMap y') := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(g.residueFieldMap y').hom.injective, fun a ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Y'.residue_surjective y' a
    obtain ⟨b, rfl⟩ := g.stalkMap_surjective y' a
    exact ⟨Y.residue _ b, congr($(Scheme.residue_residueFieldMap g y') b)⟩
  refine ⟨Spec.map (inv (g.residueFieldMap y')) ≫ Y'.fromSpecResidueField y', ?_⟩
  rw [Category.assoc, ← g.SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc,
    IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

/-- A morphism from the spectrum of a local ring factors through the local ring of any point equal
to the image of the closed point. -/
private lemma exists_eq_specMap_comp_fromSpecStalk {A : CommRingCat.{u}} [IsLocalRing A]
    (l : Spec A ⟶ X) {x : X} (h : l (closedPoint A) = x) :
    ∃ φ : X.presheaf.stalk x ⟶ A, l = Spec.map φ ≫ X.fromSpecStalk x := by
  subst h
  exact ⟨_, (Scheme.Spec_stalkClosedPointTo_fromSpecStalk l).symm⟩

/-- In a cartesian square with `g` a preimmersion, a function on `X` at `g' x'` which vanishes on
`X'` lies in the ideal `𝔪_{f x} 𝒪_{X,x}` of the fibre of `f` through `x = g' x'`: that fibre is
contained in `X'`. -/
theorem ker_stalkMap_le_map_maximalIdeal_of_isPullback [IsPreimmersion g]
    (H : IsPullback g' f' f g) (x' : X') :
    RingHom.ker (g'.stalkMap x').hom ≤
      (maximalIdeal (Y.presheaf.stalk (f (g' x')))).map (f.stalkMap (g' x')).hom := by
  have : IsPreimmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  set J := (maximalIdeal (Y.presheaf.stalk (f (g' x')))).map (f.stalkMap (g' x')).hom
  have : Nontrivial (X.presheaf.stalk (g' x') ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (map_maximalIdeal_lt_top _).ne
  have : IsLocalRing (X.presheaf.stalk (g' x') ⧸ J) :=
    .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let A : CommRingCat.{u} := .of (X.presheaf.stalk (g' x') ⧸ J)
  have : IsLocalRing A := ‹_›
  let q : X.presheaf.stalk (g' x') ⟶ A := CommRingCat.ofHom (Ideal.Quotient.mk J)
  -- The infinitesimal fibre `Spec A` of `f` at `g' x'` maps to `Y` through the point `f (g' x')`.
  let ψ : Y.residueField (f (g' x')) ⟶ A := CommRingCat.ofHom <|
    Ideal.Quotient.lift _ (q.hom.comp (f.stalkMap (g' x')).hom) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  have hψ : Y.residue (f (g' x')) ≫ ψ = f.stalkMap (g' x') ≫ q := by
    ext a
    rfl
  obtain ⟨s, hs⟩ := exists_comp_eq_fromSpecResidueField g (y := f (g' x')) (y' := f' x')
    congr($(H.w) x').symm
  have hw : (Spec.map q ≫ X.fromSpecStalk (g' x')) ≫ f = (Spec.map ψ ≫ s) ≫ g := by
    rw [Category.assoc, Category.assoc, hs, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← Spec.map_comp_assoc, ← hψ, Spec.map_comp_assoc, fromSpecResidueField]
  -- So it lifts to `X'`, and the lift is centred at `x'`.
  have hl := H.lift_fst _ _ hw
  have hc : H.lift _ _ hw (closedPoint A) = x' := by
    refine g'.isEmbedding.injective ?_
    refine congr($hl (closedPoint A)).trans ?_
    have : IsLocalHom q.hom := .of_surjective _ Ideal.Quotient.mk_surjective
    exact congr(X.fromSpecStalk (g' x') $(comap_closedPoint q.hom)).trans
      Scheme.fromSpecStalk_closedPoint
  obtain ⟨φ, hφ⟩ := exists_eq_specMap_comp_fromSpecStalk _ hc
  rw [hφ, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
    cancel_mono] at hl
  intro a ha
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  have := congr($(Spec.map_injective hl) a)
  rw [CommRingCat.comp_apply, show g'.stalkMap x' a = 0 from ha, map_zero] at this
  exact this.symm

/-- In a cartesian square with `g` a preimmersion, `x'` is a generic point of its fibre under the
base change `f'` exactly when its image is a generic point of its fibre under `f`. -/
theorem isFiberGenericPoint_iff_of_isPullback [IsPreimmersion g] (H : IsPullback g' f' f g)
    (x' : X') : f'.IsFiberGenericPoint x' ↔ f.IsFiberGenericPoint (g' x') := by
  have : IsPreimmersion g' := MorphismProperty.of_isPullback H.flip ‹_›
  have hw (z : X') : f (g' z) = g (f' z) := congr($(H.w) z)
  rw [isFiberGenericPoint_iff_forall_specializes, isFiberGenericPoint_iff_forall_specializes]
  refine ⟨fun h z hz hzx ↦ ?_, fun h z hz hzx ↦
    g'.isEmbedding.injective (h _ (by rw [hw, hw, hz]) (hzx.map g'.continuous))⟩
  obtain ⟨p, rfl, hp⟩ := Scheme.Pullback.exists_preimage_pullback z (f' x') (hz.trans (hw x'))
  have hfst : pullback.fst f g p = g' (H.isoPullback.inv p) := by
    rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst]
  have hsnd : pullback.snd f g p = f' (H.isoPullback.inv p) := by
    rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_snd]
  rw [hfst] at hzx ⊢
  rw [h _ (hsnd ▸ hp) (g'.isEmbedding.isInducing.specializes_iff.mp hzx)]

end Scheme.Hom

namespace AlgebraicCycle

/-- The ideal of the fibre of a composite `a ≫ b` through `x` is computed in two steps. -/
private lemma map_maximalIdeal_stalkMap_comp {U V W : Scheme.{u}} (a : U ⟶ V) (b : V ⟶ W) (x : U) :
    (maximalIdeal (W.presheaf.stalk ((a ≫ b) x))).map ((a ≫ b).stalkMap x).hom =
      ((maximalIdeal (W.presheaf.stalk (b (a x)))).map (b.stalkMap (a x)).hom).map
        (a.stalkMap x).hom :=
  (congrArg (fun φ : W.presheaf.stalk (b (a x)) ⟶ _ ↦ Ideal.map φ.hom _)
    (Scheme.Hom.stalkMap_comp a b x)).trans (Ideal.map_map _ _).symm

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
    rw [← map_maximalIdeal_stalkMap_comp, ← map_maximalIdeal_of_surjective _
      (g.stalkMap_surjective (f' x')), ← map_maximalIdeal_stalkMap_comp, H.w]
  rw [hmap]
  let _ := σ.toAlgebra
  let π := (Ideal.Quotient.mk (J.map σ)).comp σ
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hσ
  have hker : RingHom.ker π = J := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective' σ hσ]
    exact sup_eq_left.mpr (Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback H x')
  let e := AlgEquiv.ofCommutes (R := X.presheaf.stalk (g' x'))
    (e := RingHom.quotientKerEquivOfSurjective hπ) fun a ↦ rfl
  rw [← Module.length_eq_of_surjective (S := X.presheaf.stalk (g' x')) hσ,
    ← e.toLinearEquiv.length_eq, (Submodule.quotEquivOfEq _ _ hker).length_eq]

/-- The multiplicity of the pullback of cycles at the generic point of an integral fibre is one. -/
theorem pullbackMultiplicity_eq_one_of_isIntegral_fiber
    {E X : Scheme.{u}} (p : E ⟶ X) {v : E} [IsIntegral (p.fiber (p v))]
    (hv : p.IsFiberGenericPoint v) : pullbackMultiplicity p v = 1 := by
  let q := p.fiberToSpecResidueField (p v)
  have H : IsPullback (p.fiberι (p v)) q p (X.fromSpecResidueField (p v)) := .of_hasPullback _ _
  have hη : p.asFiber v = genericPoint (p.fiber (p v)) :=
    (p.fiberι (p v)).isEmbedding.injective
      ((p.fiberι_asFiber v).trans (hv.eq_fiberι_genericPoint rfl))
  have hm := pullbackMultiplicity_of_isPullback H (p.asFiber v)
  rw [p.fiberι_asFiber] at hm
  have hq : q.IsFiberGenericPoint (p.asFiber v) :=
    (Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H _).mpr (by rwa [p.fiberι_asFiber])
  rw [← hm, pullbackMultiplicity_of_isFiberGenericPoint _ hq]
  -- The local ring of the fibre at its generic point is a field.
  have hF : IsField ((p.fiber (p v)).presheaf.stalk (p.asFiber v)) := by
    rw [hη]
    exact Field.toIsField (p.fiber (p v)).functionField
  let _ := hF.toField
  have hI : (maximalIdeal ((Spec (X.residueField (p v))).presheaf.stalk
      (q (p.asFiber v)))).map (q.stalkMap (p.asFiber v)).hom = ⊥ :=
    (Ideal.eq_bot_or_top _).resolve_right (map_maximalIdeal_lt_top _).ne
  rw [hI, (Submodule.quotEquivOfEqBot _ rfl).length_eq, Module.length_eq_one, ENat.toNat_one]

/-- **Pullback of cycles commutes with pushforward along closed immersions.** In a cartesian
square with `g : Y' ⟶ Y` a closed immersion, `g'_* (f'^* β) = f^* (g_* β)` for every cycle `β`
on `Y'`. -/
theorem map_height_pullback_of_isClosedImmersion {R : Type*} [Semiring R]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsClosedImmersion g] [IsClosedImmersion g']
    (H : IsPullback g' f' f g) (β : AlgebraicCycle Y' R) :
    map g' Order.height Order.height (pullback f' β) =
      pullback f (map g Order.height Order.height β) := by
  ext x
  rw [pullback_apply]
  by_cases hx : x ∈ Set.range g'
  · obtain ⟨x', rfl⟩ := hx
    rw [map_height_apply_of_isClosedImmersion, pullback_apply,
      show f (g' x') = g (f' x') from congr($(H.w) x'), map_height_apply_of_isClosedImmersion,
      pullbackMultiplicity_of_isPullback H]
  · rw [map_apply_eq_zero_of_notMem_range _ _ _ _ hx, map_apply_eq_zero_of_notMem_range, zero_mul]
    rintro ⟨y', hy'⟩
    obtain ⟨p, rfl, -⟩ := Scheme.Pullback.exists_preimage_pullback x y' hy'.symm
    exact hx ⟨H.isoPullback.inv p, by rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst]⟩

end AlgebraicCycle

end AlgebraicGeometry
