/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.Ext.Comparison
import TauCeti.Algebra.Category.FGModuleCat.Residue.Ext
import TauCeti.Algebra.Category.FGModuleCat.Residue.Translate
import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Formula
import TauCeti.Algebra.Module.Injective.Cogenerator.Basic
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.RingTheory.Length

/-!
# Tests: the Auslander–Reiten translate over `ℤ/p²ℤ`

For a prime `p`, the Auslander–Reiten translate of the residue field `ℤ/pℤ` over `ℤ/p²ℤ` is
`ℤ/pℤ`, computed with any coefficient module `E` of Matlis duality. This is the case
`R = ℤ/p²ℤ`, `ε = p` of `FGModuleCat.nonempty_arTranslate_residueFG_iso`.

Both sides of the Auslander–Reiten formula `(A/ℐ)(N, τM) ≅ D Ext¹(M, N)`
(`ModuleCat.auslanderReitenFormula`) for `A = ℤ/p²ℤ` and `M = N = ℤ/pℤ` have length one. The
underlying module `Ext¹(ℤ/pℤ, ℤ/pℤ)` is the residue field (`TauCeti.residueExt1Equiv`), so it has
length one, and its Matlis dual `D Ext¹` has the same length
(`TauCeti.length_linearMap_of_forall_isMaximal`).
-/

open CategoryTheory IsLocalRing

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **`τ (ℤ/pℤ) ≅ ℤ/pℤ` over `ℤ/p²ℤ`**, for every coefficient module `E` of Matlis duality. The
residue sequence `0 ⟶ ℤ/pℤ ⟶ ℤ/p²ℤ ⟶ ℤ/pℤ ⟶ 0` is almost split, so its left-hand end is the
translate of its right-hand end. -/
example (E : Type) [AddCommGroup E] [Module (ZMod (p ^ 2)) E] [Module.Injective (ZMod (p ^ 2)) E]
    [Module.Finite (ZMod (p ^ 2)) E] (hE : ∀ 𝔪 : Ideal (ZMod (p ^ 2)), 𝔪.IsMaximal →
      Module.length (ZMod (p ^ 2)) (ZMod (p ^ 2) ⧸ 𝔪 →ₗ[ZMod (p ^ 2)] E) = 1) :
    Nonempty (FGModuleCat.arTranslate.{0, 0, 0} (ZMod (p ^ 2)) E (residueFG (ZMod (p ^ 2))) ≅
      residueFG (ZMod (p ^ 2))) :=
  FGModuleCat.nonempty_arTranslate_residueFG_iso (ZMod.maximalIdeal_prime_pow_eq_span p 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)
    (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two) E hE

/-- **Both sides of the Auslander–Reiten formula have length one** for `M = N = ℤ/pℤ`, for every
finite projective presentation of `ℤ/pℤ` computing `τ`. The left side is `Hom(ℤ/pℤ, τ(ℤ/pℤ))`
modulo injectives; the right side is the Matlis dual `D Ext¹(ℤ/pℤ, ℤ/pℤ)`. The underlying module
`Ext¹(ℤ/pℤ, ℤ/pℤ)`, computed in all modules, also has length one: it is the residue field. -/
example (E : Type) [AddCommGroup E] [Module (ZMod (p ^ 2)) E]
    [Module.Injective (ZMod (p ^ 2)) E] (hE : ∀ 𝔪 : Ideal (ZMod (p ^ 2)), 𝔪.IsMaximal →
      Module.length (ZMod (p ^ 2)) (ZMod (p ^ 2) ⧸ 𝔪 →ₗ[ZMod (p ^ 2)] E) = 1)
    (P : FiniteProjectivePresentation (residueFG (ZMod (p ^ 2))).obj) :
    Module.length (ZMod (p ^ 2))
        ((ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
            (residueFG (ZMod (p ^ 2))).obj ⟶
          (ExactStructure.abelian _).injectivelyTrivialIdeal.quotientFunctor.obj
            (ModuleCat.matlisDualTranspose (ZMod (p ^ 2)) E P)) = 1 ∧
      Module.length (ZMod (p ^ 2)) ((ExactStructure.abelian _).Ext1
        (residueFG (ZMod (p ^ 2))).obj (residueFG (ZMod (p ^ 2))).obj →ₗ[ZMod (p ^ 2)] E) = 1 ∧
      Module.length (ZMod (p ^ 2)) ((ExactStructure.abelian (ModuleCat.{0} (ZMod (p ^ 2)))).Ext1
        (residueFG (ZMod (p ^ 2))).obj (residueFG (ZMod (p ^ 2))).obj) = 1 := by
  have hExt : Module.length (ZMod (p ^ 2))
      ((ExactStructure.abelian (ModuleCat.{0} (ZMod (p ^ 2)))).Ext1
        (residueFG (ZMod (p ^ 2))).obj (residueFG (ZMod (p ^ 2))).obj) = 1 := by
    -- `ℤ/pℤ ≅ Ext¹(ℤ/pℤ, ℤ/pℤ)` in finitely generated modules, then in all modules.
    rw [← ((residueExt1Equiv (ZMod.maximalIdeal_prime_pow_eq_span p 2)
        (ZMod.natCast_mul_self_eq_zero p)
        (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two)).trans
        (FGModuleCat.ext1LinearEquiv (ZMod (p ^ 2)) _ _)).length_eq]
    exact Ideal.length_quotient_eq_one _
  rw [(ModuleCat.auslanderReitenFormula (ZMod (p ^ 2)) E P _).length_eq,
    length_linearMap_of_forall_isMaximal hE, hExt]
  exact ⟨rfl, rfl, rfl⟩

end TauCeti
