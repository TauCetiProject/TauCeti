/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.FiltrationParabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter

/-!
# The parabolic of the Hodge filtration of a point of a Shimura datum

For a point `h` of a pure Shimura datum `(G, X)`, the **filtration parabolic** `P_h` is the dynamic
parabolic `P(μ_h⁻¹)` of the opposite of the cocharacter `μ_h(z) = h_ℂ(z, 1)`, as a closed subgroup
scheme of the complex extension `G_ℂ` of the rational group
(`TauCeti.Shimura.PureDatum.filtrationParabolic`).

The comparison of the two ways to extend `G` to `ℂ` carries `P_h` to the parabolic of the Hodge
filtration of the real homomorphism `h : S → G_ℝ`
(`TauCeti.Shimura.PureDatum.map_filtrationParabolic`). So `P_h` is the stabilizer of the Hodge
filtration in every faithful representation of `G_ℝ`
(`TauCeti.DeligneTorus.toIdeal_filtrationParabolic_le_ker_iff_forall_mapsTo`), and conjugating `h`
by a real point conjugates it (`TauCeti.DeligneTorus.filtrationParabolic_smul`). For a datum with
commutative group, such as a torus datum, `P_h` is all of `G_ℂ`
(`TauCeti.Shimura.PureDatum.filtrationParabolic_eq_bot`).

See J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, and the
proof of Theorem 2.14, p. 30.
-/

public section

open CategoryTheory
open TauCeti.CommHopfAlgCat TauCeti.Cocharacter

namespace TauCeti.Shimura.PureDatum

noncomputable section

variable {D : PureDatum}

/-- **The parabolic of the Hodge filtration** of a point `h` of a pure Shimura datum: the dynamic
parabolic `P(μ_h⁻¹)` of the opposite of `μ_h`, as a closed subgroup scheme of `G_ℂ`. -/
def filtrationParabolic (h : D.Point) : HopfIdeal ℂ (baseChange (K := ℂ) D.G.obj.obj) :=
  parabolicDefiningHopfIdeal (cocharacter h).hom.oppositeCocharacter

/-- The filtration parabolic is the dynamic parabolic of the opposite of `μ_h`. -/
theorem filtrationParabolic_def (h : D.Point) :
    filtrationParabolic h = parabolicDefiningHopfIdeal (cocharacter h).hom.oppositeCocharacter :=
  (rfl)

/-- The opposite of `μ_h` is that of the cocharacter of the real homomorphism `h`, transported along
the comparison of the two ways to extend the rational group to `ℂ`. -/
private theorem oppositeCocharacter_hom_cocharacter (h : D.Point) :
    (cocharacter h).hom.oppositeCocharacter =
      (DeligneTorus.cocharacter h.val).hom.oppositeCocharacter.comp
        (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv.hom := by
  rw [cocharacter_def, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg,
    BialgHom.oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, BialgHom.comp_assoc]

/-- **Comparison with the real Hodge filtration.** The comparison `ℂ ⊗[ℚ] G ≅ ℂ ⊗[ℝ] (ℝ ⊗[ℚ] G)`
carries the filtration parabolic of `h` to the parabolic of the Hodge filtration of the real
homomorphism `h : S → G_ℝ`. -/
theorem map_filtrationParabolic (h : D.Point) :
    (filtrationParabolic h).map (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv.hom =
      DeligneTorus.filtrationParabolic h.val := by
  rw [filtrationParabolic_def, DeligneTorus.filtrationParabolic_def,
    BialgHom.parabolicDefiningHopfIdeal_eq_map_of_surjective
      (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv.hom
      (ConcreteCategory.bijective_of_isIso (baseChangeTowerIso (E := ℝ) ℚ ℂ D.G.obj.obj).inv).2,
    oppositeCocharacter_hom_cocharacter]

/-- **For a datum with commutative group the filtration parabolic is everything.** This applies to
torus data. -/
theorem filtrationParabolic_eq_bot [Coalgebra.IsCocomm ℚ D.G.obj.obj] (h : D.Point) :
    filtrationParabolic h = ⊥ := by
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := baseChange (K := ℂ) D.G.obj.obj) fun A ↦ ?_
  rw [filtrationParabolic_def, quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    _root_.TauCeti.CommHopfAlgCat.quotientPointsSubgroup_bot]
  exact parabolic_eq_top

end

end TauCeti.Shimura.PureDatum
