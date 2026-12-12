/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Reduction
public import TauCeti.Algebra.Category.ModuleCat.Tower.TowerLim
public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion

/-!
# Check: the tower `ℤ/ℓ ← ℤ/ℓ² ← ⋯` has `lim = ℤ_ℓ` and `lim¹ = 0`

The reduction `n ↦ ℤ ⧸ (ℓ)^{n+1}` of `ℤ` along the ideal `(ℓ)` (`TauCeti.ModuleTower.reduction`)
is the tower `ℤ/ℓ ← ℤ/ℓ² ← ⋯` with the quotient maps as transitions, which are surjective. In
`ModuleCat ℤ`, with `lim` and `lim¹` the kernel and cokernel of the product–difference map:

* `lim ≅ ℤ_ℓ`, through the limit of the reduction (the `(ℓ)`-adic completion of `ℤ`,
  `TauCeti.ModuleTower.limReductionEquiv`) and `PadicInt.adicCompletionRingEquiv`;
* `lim¹ = 0`, so the product–difference map `1 - s` is onto `∏ₙ ℤ/ℓ^{n+1}`: the tower is
  Mittag–Leffler, its transitions being surjective;
* every projection `lim ⟶ ℤ/ℓ^{n+1}` is surjective, since `ModuleCat ℤ` is replete
  (`TauCeti.IsReplete.epi_π_app`).
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.Examples.AdicReductionTower

variable (ℓ : ℕ)

/-- The tower `ℤ/ℓ ← ℤ/ℓ² ← ⋯`: the reduction of `ℤ` along `(ℓ)`, with terms `ℤ ⧸ (ℓ)^{n+1}`. -/
noncomputable abbrev zmodPowTower : ModuleTower.{0} ℤ :=
  ModuleTower.reduction (Ideal.span {(ℓ : ℤ)}) ℤ

/-- The transitions of `ℤ/ℓ ← ℤ/ℓ² ← ⋯` are surjective. -/
theorem transition_surjective (n : ℕ) : Function.Surjective ((zmodPowTower ℓ).transition n) :=
  (ModuleTower.isAdicSystem_reduction _ ℤ).transition_surjective n

/-- The tower `ℤ/ℓ ← ℤ/ℓ² ← ⋯` has `lim ≅ ℤ_ℓ`. -/
noncomputable def towerLimIsoPadicInt [Fact ℓ.Prime] :
    (zmodPowTower ℓ).towerLim ≅ ModuleCat.of ℤ ℤ_[ℓ] :=
  ModuleTower.towerLimIso _ ≪≫ (ModuleTower.limReductionEquiv _ ℤ ≪≫ₗ
    (PadicInt.adicCompletionRingEquiv ℓ).symm.toAddEquiv.toIntLinearEquiv).toModuleIso

/-- The tower `ℤ/ℓ ← ℤ/ℓ² ← ⋯` has `lim¹ = 0`. -/
theorem isZero_towerLimOne : IsZero (zmodPowTower ℓ).towerLimOne := by
  have := (zmodPowTower ℓ).subsingleton_limOne_of_isMittagLeffler
    ((zmodPowTower ℓ).isMittagLeffler_of_surjective (transition_surjective ℓ))
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (ModuleTower.towerLimOneIso _)

/-- The product–difference map `1 - s` of `ℤ/ℓ ← ℤ/ℓ² ← ⋯` is onto `∏ₙ ℤ/ℓ^{n+1}`. -/
theorem epi_towerDifference : Epi (zmodPowTower ℓ).towerDifference :=
  Preadditive.epi_of_isZero_cokernel _ (isZero_towerLimOne ℓ)

/-- Every projection `lim ⟶ ℤ/ℓ^{n+1}` of `ℤ/ℓ ← ℤ/ℓ² ← ⋯` is surjective. -/
theorem towerLimCone_π_app_surjective (n : ℕ) :
    Function.Surjective ((zmodPowTower ℓ).towerLimCone.π.app (op n)) :=
  (ModuleCat.epi_iff_surjective _).1 <| IsReplete.epi_π_app
    (fun n ↦ (ModuleCat.epi_iff_surjective _).2 <| by
      simpa only [ModuleTower.transition_def] using transition_surjective ℓ n)
    (zmodPowTower ℓ).isLimitTowerLimCone n

end TauCeti.Examples.AdicReductionTower
