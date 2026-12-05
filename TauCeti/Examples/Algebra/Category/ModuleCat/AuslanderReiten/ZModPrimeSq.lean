/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
import TauCeti.Algebra.Category.FGModuleCat.Residue.Ext
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Formula
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.Nilpotent

/-!
# Tests: the Auslander–Reiten formula over `ℤ/p²ℤ`

For a prime `p`, take `A = R = ℤ/p²ℤ` and `M = N = ℤ/pℤ`, with a coefficient module `E` of
Matlis duality. Both sides of the Auslander–Reiten formula
`(A/ℐ)(N, τM) ≅ D Ext¹(M, N)` (`ModuleCat.auslanderReitenFormula`) have length one over `ℤ/p²ℤ`.
The `Ext¹` side is the residue field (`TauCeti.residueExt1Equiv`), and so its dual has length one
by the choice of `E`.
-/

open CategoryTheory IsLocalRing

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **The `Ext¹` side has length one.** -/
example :
    Module.length (ZMod (p ^ 2)) ((ExactStructure.abelian (ModuleCat.{0} (ZMod (p ^ 2)))).Ext1
      (residueFG (ZMod (p ^ 2))).obj (residueFG (ZMod (p ^ 2))).obj) = 1 := by
  -- `ℤ/pℤ ≅ Ext¹(ℤ/pℤ, ℤ/pℤ)` in finitely generated modules, then in all modules.
  rw [← ((residueExt1Equiv (ZMod.maximalIdeal_prime_pow_eq_span p 2)
      (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)
      (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two)).trans
      (FGModuleCat.ext1LinearEquiv (ZMod (p ^ 2)) _ _)).length_eq]
  have : IsSimpleModule (ZMod (p ^ 2)) (ZMod (p ^ 2) ⧸ maximalIdeal (ZMod (p ^ 2))) :=
    isSimpleModule_iff_quot_maximal.2 ⟨_, inferInstance, ⟨LinearEquiv.refl _ _⟩⟩
  exact Module.length_eq_one _ _

/-- **The stable `Hom` side has length one**, for every finite projective presentation of
`ℤ/pℤ` computing `τ`: by the formula it is the dual of the `Ext¹` side, `Hom(ℤ/pℤ, E)`. -/
example (E : Type) [AddCommGroup E] [Module (ZMod (p ^ 2)) E]
    [Module.Injective (ZMod (p ^ 2)) E] (hE : ∀ 𝔪 : Ideal (ZMod (p ^ 2)), 𝔪.IsMaximal →
      Module.length (ZMod (p ^ 2)) (ZMod (p ^ 2) ⧸ 𝔪 →ₗ[ZMod (p ^ 2)] E) = 1)
    (P : FiniteProjectivePresentation (residueFG (ZMod (p ^ 2))).obj) :
    Module.length (ZMod (p ^ 2))
      ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
          (residueFG (ZMod (p ^ 2))).obj ⟶
        (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
          (ModuleCat.matlisDualTranspose (ZMod (p ^ 2)) E P)) = 1 := by
  let e := (residueExt1Equiv (ZMod.maximalIdeal_prime_pow_eq_span p 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)
    (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two)).trans
    (FGModuleCat.ext1LinearEquiv (ZMod (p ^ 2)) _ _)
  rw [(ModuleCat.auslanderReitenFormula (ZMod (p ^ 2)) E P _).length_eq,
    ← (e.arrowCongr (LinearEquiv.refl (ZMod (p ^ 2)) E)).length_eq]
  exact hE _ inferInstance

end TauCeti
