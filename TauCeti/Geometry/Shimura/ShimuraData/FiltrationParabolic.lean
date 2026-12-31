/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.FiltrationParabolic.Lie
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
public import TauCeti.Geometry.Shimura.ShimuraData.Cocharacter

/-!
# The parabolic of the Hodge filtration of a point of a Shimura datum

For a point `h` of a pure Shimura datum `(G, X)`, the **filtration parabolic** `P_h` is the dynamic
parabolic `P(μ_h⁻¹)` of the opposite of the cocharacter `μ_h(z) = h_ℂ(z, 1)`, as a closed subgroup
scheme of the complex extension `G_ℂ` of the rational group
(`TauCeti.Shimura.PureDatum.filtrationParabolic`). Conjugating `h` by a rational point `γ`
conjugates `P_h` by `γ` (`TauCeti.Shimura.PureDatum.filtrationParabolic_smul`), and for a datum with
commutative group, such as a torus datum, `P_h` is all of `G_ℂ`
(`TauCeti.Shimura.PureDatum.filtrationParabolic_eq_bot`).

The comparison of the two ways to extend `G` to `ℂ` carries `P_h` to the parabolic
`TauCeti.DeligneTorus.filtrationParabolic h.val` of the Hodge filtration of the real homomorphism
`h : S → G_ℝ` (`TauCeti.Shimura.PureDatum.map_filtrationParabolic`). That real parabolic is the
stabilizer of the Hodge filtration in every faithful representation of `G_ℝ`
(`TauCeti.DeligneTorus.toIdeal_filtrationParabolic_le_ker_iff_mapsTo_baseChange_hodgeFiltration`),
and conjugating `h` by a real point conjugates it (`TauCeti.DeligneTorus.filtrationParabolic_smul`).

Shimura's axiom SV1, which holds at every point of a pure datum, makes the Lie algebras of this
real parabolic and of its Levi subgroup explicit. The following are in the namespace
`TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes`. Identifying the Lie algebra of `G_ℂ` with
`𝔤_ℂ`, the Lie algebra of the parabolic is `F⁰ 𝔤_ℂ = 𝔤^{0,0} ⊕ 𝔤^{1,-1}`
(`lieSubalgebra_filtrationParabolic_toSubmodule`), that of the dynamic unipotent subgroup
`U(μ_h⁻¹)`, its unipotent radical for the reductive group of a pure datum, is `𝔤^{1,-1}`, and that
of the centralizer of `μ_h` is `𝔨_ℂ`, the complexification of the Lie subalgebra `𝔨 ⊆ 𝔤`
centralizing `h` (`lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule`).

See J. S. Milne, *Introduction to Shimura varieties*, §2, *Flag varieties*, pp. 23–24, and the
proof of Theorem 2.14, p. 30.
-/

public section

open CategoryTheory
open TauCeti.CommHopfAlgCat TauCeti.Cocharacter
open scoped TensorProduct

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

/-- The points of the filtration parabolic are the points of the dynamic parabolic of the opposite
of `μ_h`, over every complex algebra. -/
@[simp]
theorem quotientPointsSubgroup_filtrationParabolic (h : D.Point) (A : CommAlgCat ℂ) :
    quotientPointsSubgroup (baseChange (K := ℂ) D.G.obj.obj) (filtrationParabolic h) A =
      parabolic A (cocharacter h).hom.oppositeCocharacter :=
  quotientPointsSubgroup_parabolicDefiningHopfIdeal _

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
    cocharacter_def, _root_.CommHopfAlgCat.hom_comp, BialgHom.oppositeCocharacter_comp]

/-- **Conjugation.** Conjugating a point `h` by a rational point `γ` conjugates the filtration
parabolic by the image of `γ` in `G(ℂ)`: `P_{γhγ⁻¹} = γ P_h γ⁻¹`. -/
theorem filtrationParabolic_smul (γ : D.RationalPoints) (h : D.Point) :
    filtrationParabolic (γ • h) =
      (filtrationParabolic h).conjugate (AlgHom.pointsBaseChange ℂ γ) := by
  rw [filtrationParabolic_def, filtrationParabolic_def, cocharacter_smul,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.oppositeCocharacter_comp,
    _root_.CommHopfAlgCat.innerConjugationIso_hom_hom, ← BialgHom.conjCocharacter_def,
    BialgHom.parabolicDefiningHopfIdeal_conjCocharacter]

/-- **For a datum with commutative group the filtration parabolic is everything.** This applies to
torus data. -/
theorem filtrationParabolic_eq_bot [Coalgebra.IsCocomm ℚ D.G.obj.obj] (h : D.Point) :
    filtrationParabolic h = ⊥ :=
  BialgHom.parabolicDefiningHopfIdeal_eq_bot _

end

end TauCeti.Shimura.PureDatum

namespace TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes

variable {H : CommHopfAlgCat.{0} ℝ} [Module.Finite ℝ (Bialgebra.CotangentSpace ℝ H)]
  {h : H ⟶ CommHopfAlgCat.of ℝ S} (hh : HasShimuraAdjointHodgeTypes h)
include hh

/-- **Under SV1 the Lie algebra of the filtration parabolic is `F⁰ 𝔤_ℂ = 𝔤^{0,0} ⊕ 𝔤^{1,-1}`.**
Under the identification of the Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the Lie algebra of
`P_h = P(μ_h⁻¹)` is the step `F⁰` of the Hodge structure of weight zero on `𝔤`. -/
theorem lieSubalgebra_filtrationParabolic_toSubmodule :
    ((filtrationParabolic h).lieSubalgebra (B := ℂ)).toSubmodule =
      ((hh.hodgeStructure.F 0).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap).map
          (Derivation.cotangentLinearEquiv (R := ℂ) (A := ℂ ⊗[ℝ] H) (B := ℂ)).toLinearMap := by
  rw [DeligneTorus.lieSubalgebra_filtrationParabolic_toSubmodule,
    hh.biSup_iSup_adjointHodgeComponent]

/-- **Under SV1 the Lie algebra of the dynamic unipotent subgroup `U(μ_h⁻¹)` is `𝔤^{1,-1}`.** Under
the identification of the Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the Lie algebra of `U(μ_h⁻¹)` is the
adjoint Hodge component of type `(1, -1)`. -/
theorem lieSubalgebra_unipotentDefiningHopfIdeal_oppositeCocharacter_toSubmodule :
    ((cocharacter h).hom.oppositeCocharacter.unipotentDefiningHopfIdeal.lieSubalgebra
        (B := ℂ)).toSubmodule =
      ((adjointHodgeComponent h 1 (-1)).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap).map
          (Derivation.cotangentLinearEquiv (R := ℂ) (A := ℂ ⊗[ℝ] H) (B := ℂ)).toLinearMap := by
  rw [DeligneTorus.lieSubalgebra_unipotentDefiningHopfIdeal_oppositeCocharacter_toSubmodule,
    hh.biSup_iSup_adjointHodgeComponent, hh.hodgeStructure_F_one]

/-- **Under SV1 the Lie algebra of the Levi subgroup of the filtration parabolic is `𝔨_ℂ`.** Under
the identification of the Lie algebra of `G_ℂ` with `ℂ ⊗[ℝ] 𝔤`, the Lie algebra of the centralizer
`Z(μ_h)` of `μ_h` is the complexification of the Lie subalgebra `𝔨 ⊆ 𝔤` centralizing `h`. -/
theorem lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule :
    ((leviDefiningHopfIdeal (cocharacter h).hom).lieSubalgebra (B := ℂ)).toSubmodule =
      (((centralizerLieSubalgebra h).toSubmodule.baseChange ℂ).map
        (Derivation.cotangentDualBaseChangeEquiv ℝ ℂ H).toLinearMap).map
          (Derivation.cotangentLinearEquiv (R := ℂ) (A := ℂ ⊗[ℝ] H) (B := ℂ)).toLinearMap := by
  rw [DeligneTorus.lieSubalgebra_leviDefiningHopfIdeal_cocharacter_toSubmodule,
    hh.iSup_adjointHodgeComponent, neg_zero, baseChange_centralizerLieSubalgebra]

end TauCeti.DeligneTorus.HasShimuraAdjointHodgeTypes
