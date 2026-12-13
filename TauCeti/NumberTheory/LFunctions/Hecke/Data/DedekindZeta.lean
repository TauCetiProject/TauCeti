/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.Hecke.Data.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.TrivialZeros

/-!
# The trivial primitive Hecke character

The trivial character has the Dedekind zeta card, except that its coefficients count only
nonzero ideals. The two completed functions agree everywhere, since both are in meromorphic
normal form. In particular the root number extracted from the primitive series is one.
-/

public section

open NumberField NumberField.InfinitePlace

namespace TauCeti.LFunctions

open GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The only difference between the trivial Hecke card and the Dedekind card is that the
latter counts the zero ideal at index zero. -/
theorem heckeData_one :
    heckeData K 1 =
      { dedekindZetaData K with coeff := Function.update (dedekindZetaData K).coeff 0 0 } := by
  classical
  let d := dedekindZetaData K
  have h := AnalyticLFunctionData.eqOffZero_update_coeff_zero d 0
  have ha : (heckeData K 1).coeff = Function.update d.coeff 0 0 := by
    funext n
    rw [heckeData_coeff, PrimitiveRayClassCharacter.character_one,
      RayClassCharacter.toUnitaryIdealWeight_one, normCoeff_toIdealArithmeticFunction_one_apply]
    simp [Function.update_apply, d]
  have hN : (heckeData K 1).conductor = d.conductor := by
    apply PNat.eq
    simp [d]
  have hR : (heckeData K 1).gammaR = d.gammaR := by
    simp [d, nrRealPlaces]
  have hC : (heckeData K 1).gammaC = d.gammaC := by simp [d]
  have hp : (heckeData K 1).polarOrder = d.polarOrder := by simp [d]
  have hn : d.completed 2 ≠ 0 := by
    rw [dedekindZetaData_completed, ← completedDedekindZeta_one_sub K 2]
    exact completedDedekindZeta_ne_zero_of_re_neg K (by norm_num)
  rw [heckeData_eq_ofSeries, ha, hN, hR, hC, hp]
  exact AnalyticLFunctionData.ofSeries_eq
    (h.hasDirichletAgreement (dedekindZetaData_hasDirichletAgreement K))
    (h.hasFunctionalEquation (dedekindZetaData_hasFunctionalEquation K))
    (by simpa only [d, dedekindZetaData_completed] using meromorphicNFOn_completedDedekindZeta K)
    (by simp [d]) hn

/-- The trivial primitive completion is completed Dedekind zeta, even at zero and one. -/
@[simp] theorem completedHeckeLFunction_one :
    completedHeckeLFunction K 1 = completedDedekindZeta K := by
  rw [← heckeData_completed, heckeData_one]
  exact dedekindZetaData_completed K

/-- The trivial primitive character has root number one. -/
@[simp] theorem heckeRootNumber_one : heckeRootNumber K 1 = 1 := by
  rw [← heckeData_rootNumber, heckeData_one]
  exact dedekindZetaData_rootNumber K

end TauCeti.LFunctions
