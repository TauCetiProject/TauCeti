/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Connes

/-!
# Connes' operator on `HH_0` of a polynomial ring

For `A = R[X]`, Connes' operator sends the class of `X ^ m` in `HH_0` to `ε_1 (d (X ^ m))`, the
class of `m X ^ (m - 1) ⊗ X` in `HH_1`. This is the computation
`B [X ^ m] = [1 ⊗ X ^ m] = m [X ^ (m - 1) ⊗ X]`.
-/

public section

open Polynomial TauCeti.normalizedHochschildChains

namespace TauCeti.Examples.HKRConnes

variable (R : Type*) [CommRing R]

/-- `B [X ^ m] = m [X ^ (m - 1) ⊗ X]` in the normalized Hochschild homology of `R[X]`. -/
theorem homologyB_X_pow (m : ℕ) :
    homologyB R R[X] 0 (antisymmetrizedClass R R[X] 0 (X ^ m) Fin.elim0) =
      antisymmetrizedClass R R[X] 1 (m • X ^ (m - 1)) ![X] := by
  have hcons : (Fin.cons (X ^ m) Fin.elim0 : Fin 1 → R[X]) = ![X ^ m] := by
    funext i
    rw [Fin.fin_one_eq_zero i, Fin.cons_zero, Matrix.cons_val_zero]
  have hD : (fun i : Fin 1 ↦ KaehlerDifferential.D R R[X] (![X ^ m] i)) =
      fun i : Fin 1 ↦ (m • X ^ (m - 1) : R[X]) • KaehlerDifferential.D R R[X] (![X] i) := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp only [Matrix.cons_val_zero, Derivation.leibniz_pow, smul_assoc]
  have hsmul := (exteriorPower.ιMulti R[X] 1).toMultilinearMap.map_smul_univ
    (fun _ ↦ (m • X ^ (m - 1) : R[X])) (fun i ↦ KaehlerDifferential.D R R[X] (![X] i))
  simp only [AlternatingMap.coe_multilinearMap, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, pow_one, RingHom.id_apply] at hsmul
  rw [homologyB_antisymmetrizedClass, hcons, ← hkrAntisymmetrization_ιMulti, hD, hsmul,
    hkrAntisymmetrization_smul_ιMulti]

end TauCeti.Examples.HKRConnes
