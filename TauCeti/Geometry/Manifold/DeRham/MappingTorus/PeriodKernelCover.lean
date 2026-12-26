/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import TauCeti.Geometry.Manifold.DeRham.MappingTorus.TimeClass
public import TauCeti.Geometry.Manifold.DeRham.PrimitiveSpace

/-!
# The periods of the time form of a mapping torus and its period-kernel cover

Let `φ` be a diffeomorphism of a smooth manifold `M` and `Y_φ` its smooth mapping torus, with
closed time form `dt` (`TauCeti.SmoothMappingTorus.timeForm`). The periods of `dt` along loops of
`Y_φ` are integers, since they factor through the time period homomorphism
`N : H₁(Y_φ; ℤ) → ℤ` (`TauCeti.SmoothMappingTorus.intTimePeriodHom`)
(`TauCeti.SmoothMappingTorus.range_periodHom_timeForm_le`). When the fibre `M` is path-connected,
`N` is onto, and since the Hurewicz map is onto as well, the group of periods of `dt` at every
point is exactly `ℤ` (`TauCeti.SmoothMappingTorus.range_periodHom_timeForm`). The hypothesis is
needed: for the mapping torus of the exchange of two points, a loop has to wind around twice
before it closes up, and the periods form `2ℤ`.

The *period-kernel cover* of `dt` is a connected component of the covering space of local
primitives of `dt` (`TauCeti.PrimitiveSpace`). It is the smallest cover on which `dt` becomes
exact, and its deck group is the group of periods
(`TauCeti.PrimitiveSpace.componentDeckEquiv`). So for a path-connected fibre its deck group is
infinite cyclic (`TauCeti.SmoothMappingTorus.timeFormComponentDeckEquiv`), and the deck
transformation labelled `n` adds `n` to the value of the primitive
(`TauCeti.SmoothMappingTorus.value_deck_apply_eq_add_timeFormComponentDeckEquiv`), whatever the
monodromy `φ` and however large the group `H₁(Y_φ; ℤ)` may be. For the Klein bottle, the mapping
torus of a reflection of the circle, this cover is covered twice by the abelian cover with deck
group `ℤ × ℤ/2` (`TauCeti.KleinBottle.AbelianCover`).

## Main results

* `TauCeti.SmoothMappingTorus.range_periodHom_timeForm_le`: the periods of the time form are
  integers.
* `TauCeti.SmoothMappingTorus.range_periodHom_timeForm`: for a path-connected fibre they are all
  the integers.
* `TauCeti.SmoothMappingTorus.timeFormComponentDeckEquiv`: for a path-connected fibre the deck
  group of the period-kernel cover of the time form is `ℤ`.

## References

* M. Farber, *Topology of Closed One-Forms*, Section 1.1 (the period homomorphism and the covering
  of local primitives).
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §1.2 (a connected abelian cover on which a closed one-form is exact).
-/

public section

noncomputable section

open TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti.SmoothMappingTorus

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [LocallyCompactSpace M] (φ : M ≃ₘ⟮I, I⟯ M)

/-- **The periods of the time form are integers.** The period of the time form `dt` along a loop
of the mapping torus is the time period of its Hurewicz class, an integer. -/
theorem range_periodHom_timeForm_le (z : SmoothMappingTorus φ) :
    (periodHom (timeForm φ).val z).range ≤ AddSubgroup.zmultiples 1 := by
  rintro _ ⟨g, rfl⟩
  rw [← ofMul_toMul g, ← homologyPeriodHom_hurewicz₁, ← timePeriodHom_def,
    ← intCast_intTimePeriodHom]
  exact ⟨_, zsmul_one _⟩

/-- **The periods of the time form are the integers.** For a path-connected fibre `M`, the periods
of the time form `dt` along the loops at any point of the mapping torus form the subgroup
`ℤ ⊆ ℝ`. -/
theorem range_periodHom_timeForm [PathConnectedSpace M] (z : SmoothMappingTorus φ) :
    (periodHom (timeForm φ).val z).range = AddSubgroup.zmultiples 1 := by
  refine le_antisymm (range_periodHom_timeForm_le φ z) ?_
  rw [AddSubgroup.zmultiples_le]
  -- A homology class of time period one, represented by a loop at `z`.
  obtain ⟨c, hc⟩ := intTimePeriodHom_surjective φ 1
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv (X := TopCat.of (SmoothMappingTorus φ)) z
    (.refl ℤ)).surjective c
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a.toMul
  refine ⟨Additive.ofMul g, ?_⟩
  rw [← homologyPeriodHom_hurewiczHomologyAddEquiv, ← timePeriodHom_def,
    ← intCast_intTimePeriodHom]
  exact_mod_cast hc

/-- **The deck group of the period-kernel cover of a mapping torus is `ℤ`.** For a
path-connected fibre, the connected component of a point `e` of the covering space of local
primitives of the time form, the smallest cover on which the time form is exact, has deck group
the group of periods of the time form, which is `ℤ`. -/
def timeFormComponentDeckEquiv [PathConnectedSpace M] (e : PrimitiveSpace (timeForm φ).val) :
    deck (fun y : connectedComponent e ↦ PrimitiveSpace.proj (timeForm φ).val y) ≃*
      Multiplicative ℤ :=
  (PrimitiveSpace.componentDeckEquiv (isSmoothForm_timeForm φ) (mextDeriv_timeForm φ) e).symm.trans
    ((AddEquiv.addSubgroupCongr (range_periodHom_timeForm φ _)).trans
      (AddSubgroup.zmultiplesEquivInt one_ne_zero)).toMultiplicative

/-- The integer labelling a deck transformation of the period-kernel cover of the time form is
the period of the time form that the deck transformation corresponds to. -/
theorem coe_toAdd_timeFormComponentDeckEquiv_apply [PathConnectedSpace M]
    (e : PrimitiveSpace (timeForm φ).val)
    (d : deck (fun y : connectedComponent e ↦ PrimitiveSpace.proj (timeForm φ).val y)) :
    ((timeFormComponentDeckEquiv φ e d).toAdd : ℝ) =
      ((PrimitiveSpace.componentDeckEquiv (isSmoothForm_timeForm φ) (mextDeriv_timeForm φ)
        e).symm d).toAdd := by
  -- `zmultiplesEquivInt` reads off the integer `n` of a period `n • 1`.
  have hint (c : AddSubgroup.zmultiples (1 : ℝ)) :
      ((AddSubgroup.zmultiplesEquivInt one_ne_zero c : ℤ) : ℝ) = c := by
    conv_rhs => rw [← (AddSubgroup.zmultiplesEquivInt one_ne_zero).symm_apply_apply c]
    rw [AddSubgroup.coe_zmultiplesEquivInt_symm_apply, zsmul_one]
  simp [timeFormComponentDeckEquiv, hint]

/-- The deck transformation of the period-kernel cover of the time form labelled by an integer `n`
adds `n` to the value of the local primitive at every point. -/
theorem value_deck_apply_eq_add_timeFormComponentDeckEquiv [PathConnectedSpace M]
    (e : PrimitiveSpace (timeForm φ).val)
    (d : deck (fun y : connectedComponent e ↦ PrimitiveSpace.proj (timeForm φ).val y))
    (y : connectedComponent e) :
    PrimitiveSpace.value (timeForm φ).val (d.val y) =
      PrimitiveSpace.value (timeForm φ).val y + (timeFormComponentDeckEquiv φ e d).toAdd := by
  rw [PrimitiveSpace.value_deck_apply_eq_add_componentDeckEquiv_symm (isSmoothForm_timeForm φ)
    (mextDeriv_timeForm φ) e d y, coe_toAdd_timeFormComponentDeckEquiv_apply]

end TauCeti.SmoothMappingTorus
