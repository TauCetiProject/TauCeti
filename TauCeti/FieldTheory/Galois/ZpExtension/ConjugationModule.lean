/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ConjugationModule
public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
import TauCeti.Algebra.Algebra.Tower

/-!
# The arithmetic module in the power-series coordinate of a ℤₚ-extension

The coordinate at a topological generator of Gal(L/K) transports the completed conjugation
module to the one-variable power-series ring. Its variable acts as the generator minus the
identity.
-/

public section

open scoped IsMulCommutative PowerSeries.WithPiTopology

namespace TauCeti.ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [Normal K E] [IsMulCommutative Gal(E/L)]
  (Z : ZpExtension p K L) (hX : IsProP p Gal(E/L)) {γ : Gal(L/K)}
  (hγ : (Subgroup.closure ({γ} : Set Gal(L/K))).topologicalClosure = ⊤)

/-- The arithmetic module of a ℤ_p-extension in the power-series coordinate at a
topological generator. -/
@[instance_reducible]
noncomputable def arithmeticPowerSeriesAction :
    Module (PowerSeries ℤ_[p]) (Additive Gal(E/L)) :=
  letI := Z.isAbelianGalois
  letI := Z.infinite_gal
  letI := arithmeticCompletedAction K L E hX
  Module.compHom _ (completedGroupAlgebra.powerSeriesCoordinate
    Z.isProP hγ).toRingHom

/-- A power series acts through its image in the completed group algebra. -/
theorem arithmeticPowerSeriesAction_smul (f : PowerSeries ℤ_[p]) (x : Additive Gal(E/L)) :
    (letI := Z.arithmeticPowerSeriesAction hX hγ; f • x) =
      (letI := Z.isAbelianGalois
       letI := Z.infinite_gal
       letI := arithmeticCompletedAction K L E hX
       completedGroupAlgebra.powerSeriesCoordinate Z.isProP hγ f • x) := (rfl)

/-- In the power-series coordinate, the variable acts by the chosen generator minus the
identity, with the generator acting by conjugation by any lift. -/
theorem arithmeticPowerSeriesAction_X_smul (σ : Gal(E/K))
    (hσ : letI := Z.isAbelianGalois; AlgEquiv.restrictNormalHom L σ = γ) (x : Gal(E/L)) :
    letI := Z.arithmeticPowerSeriesAction hX hγ
    (PowerSeries.X : PowerSeries ℤ_[p]) • Additive.ofMul x =
      Additive.ofMul ((letI := Z.isAbelianGalois; galoisGroupExtension K L E).conjAct σ x) -
        Additive.ofMul x := by
  let := Z.isAbelianGalois
  have := Z.infinite_gal
  let := arithmeticCompletedAction K L E hX
  rw [arithmeticPowerSeriesAction_smul, completedGroupAlgebra.powerSeriesCoordinate_X,
    sub_smul, one_smul, ← hσ, arithmeticCompletedAction_of_smul]

/-- The power-series action is continuous for the product topology on power series and the
Krull topology on the relative Galois group. -/
theorem continuousSMul_arithmeticPowerSeriesAction :
    letI := Z.arithmeticPowerSeriesAction hX hγ
    ContinuousSMul (PowerSeries ℤ_[p]) (Additive Gal(E/L)) := by
  let := Z.isAbelianGalois
  have := Z.infinite_gal
  let := arithmeticCompletedAction K L E hX
  have := continuousSMul_arithmeticCompletedAction K L E hX
  let := Z.arithmeticPowerSeriesAction hX hγ
  exact MulAction.continuousSMul_compHom
    (f := (completedGroupAlgebra.powerSeriesCoordinate Z.isProP hγ).toRingHom.toMonoidHom)
    (completedGroupAlgebra.continuous_powerSeriesCoordinate Z.isProP hγ)

/-- Coefficients of power series act by the original p-adic scalar action. -/
theorem isScalarTower_arithmeticPowerSeriesAction :
    letI := Normal.tower_top_of_normal K L E
    letI := hX.module
    letI := Z.arithmeticPowerSeriesAction hX hγ
    IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) (Additive Gal(E/L)) := by
  let := Z.isAbelianGalois
  have := Z.infinite_gal
  let := Normal.tower_top_of_normal K L E
  let := hX.module
  let := arithmeticCompletedAction K L E hX
  have := isScalarTower_arithmeticCompletedAction K L E hX
  let := Z.arithmeticPowerSeriesAction hX hγ
  exact (completedGroupAlgebra.powerSeriesCoordinate Z.isProP hγ).toAlgHom.isScalarTower_compHom

end TauCeti.ZpExtension
