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
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Pullback of cycles and base change along preimmersions

Consider a cartesian square of schemes, with `g' : X' ⟶ X` and `f' : X' ⟶ Y'` over `f : X ⟶ Y` and
a preimmersion `g : Y' ⟶ Y`, for instance a closed immersion. The fibre of `f'` over a point `y'`
is the fibre of `f` over `g y'`, so the multiplicities which define the pullback of cycles agree,
`m_{f'}(x') = m_f(g' x')`. For `g` a closed immersion the pushforward only relabels the
coefficients, so pullback commutes with it, `g'_* (f'^* β) = f^* (g_* β)`. No finiteness, flatness
or base field is needed.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.pullbackMultiplicity_of_isPullback`: multiplicities under base
  change along a preimmersion.
* `AlgebraicGeometry.AlgebraicCycle.map_height_pullback_of_isClosedImmersion`: pullback commutes
  with pushforward along closed immersions.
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
  rw [hmap]
  let _ := σ.toAlgebra
  let π := (Ideal.Quotient.mk (J.map σ)).comp σ
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective.comp hσ
  have hker : RingHom.ker π = J := by
    rw [← RingHom.comap_ker, Ideal.mk_ker, Ideal.comap_map_of_surjective' σ hσ]
    exact sup_eq_left.mpr (Scheme.Hom.ker_stalkMap_le_map_maximalIdeal_of_isPullback H x')
  -- `e` commutes with the algebra maps by definition: `quotientKerEquivOfSurjective` sends the
  -- class of `a` to `π a = mk (σ a)`, and the algebra map into the quotient is `mk` composed with
  -- the algebra map `σ` of the local `σ.toAlgebra` instance (`Ideal.Quotient.algebraMap_eq`).
  let e := AlgEquiv.ofCommutes (R := X.presheaf.stalk (g' x'))
    (e := RingHom.quotientKerEquivOfSurjective hπ) fun a ↦ rfl
  rw [← Module.length_eq_of_surjective (S := X.presheaf.stalk (g' x')) hσ,
    ← e.toLinearEquiv.length_eq, (Submodule.quotEquivOfEq _ _ hker).length_eq]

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
