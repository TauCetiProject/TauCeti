/-
Copyright (c) 2026 Leonardo Rastelli, Fedor K. Popov and the Tau Ceti contributors.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.NormalOrder.Field
public import TauCeti.Algebra.Lie.Current.Sugawara.Basic
public import TauCeti.Algebra.Lie.Killing.Basic

/-!
# The Sugawara current field on a smooth module

For a Killing Lie algebra L over a field K and an invariant symmetric form Φ,
contracting the normally ordered current fields with the Killing Casimir tensor
produces a field whose coefficient `[[n + 1]]` acts by the completed Sugawara mode S_n
on every smooth module over the level-a central quotient. Finite-dimensionality
of L follows from the Killing property.

## References

* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §2.5.10.
* V. G. Kac, *Vertex Algebras for Beginners*, 2nd ed., §2.3 and §5.7.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §3.1.
* F. K. Popov and L. Rastelli, [Lean_VOA](https://github.com/Fedor-Popov/Lean_VOA),
  VOA/Examples/HeisenbergConformal.lean, Y_omega_eq_sugawara and
  Lvir_eq_mode_Y_omega,
  revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
-/

public section

noncomputable section

open scoped TensorProduct VertexOperator
open VertexOperator
open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

namespace TauCeti.CurrentAlgebra

attribute [local instance] TauCeti.finite_of_isKilling

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [AddCommGroup M] [Module K M]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

variable [Module (CentralQuotient K
    (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs)) a) M]
  [IsScalarTower K (CentralQuotient K
    (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs)) a) M]
  (hM : smoothModules (fun N : ℕ ↦ orderLeftIdeal Φ hΦ hΦs a N)
    (ModuleCat.of (CentralQuotient K
      (centralElement (twoCocycleOfBilinear K L Φ hΦ hΦs)) a) M))

local notation "J" => currentField (envelopingAction (M := M) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (Eq.mp (congrArg (fun S ↦ S (ModuleCat.of _ M))
      (smoothModules_orderLeftIdeal_natCast Φ hΦ hΦs a)) hM))

/-- The Casimir contraction of normally ordered currents acts coefficientwise by S_n. -/
theorem ncoeff_normalOrder_currentField_casimir_apply_eq_limSmul (n : ℤ) (v : M) :
    ((TensorProduct.lift (normalOrderₗ.compl₁₂ J J) (killingForm K L).casimir)[[n + 1]]) v =
      ModuleTower.limSmul hM (sugawaraMode Φ hΦ hΦs a n) v := by
  let b := Module.finBasis K L
  rw [casimir_killingForm_eq_sum b, map_sum]
  simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, normalOrderₗ_apply]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]
  obtain ⟨N, hv⟩ := smoothModules_iff.1 hM v
  rw [limSmul_sugawaraMode hM b n hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only using ncoeff_normalOrder_currentField_apply_eq_sum Φ hΦ hΦs a hM
    n (b i) (killingDualBasis b i) hv

end TauCeti.CurrentAlgebra
