/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.SpecialLinear

/-!
# The critical fibres of `sl n`

Let `K` be a field of characteristic zero, let `n = m + 1`, and let `Û` be the completed enveloping
algebra of the residue central extension of `sl n ((t))` at the critical level, with center `Z`. An
`m`-tuple `q` of Laurent series over `K` gives a character `χ_q` of `Z`
(`TauCeti.CurrentAlgebra.slCentralCharacter`), and so a category of discrete `Û`-modules on which
`Z` acts through `χ_q`. This file describes these categories by the modes of central states of the
affine vertex algebra.

* A discrete module lies in the fibre at `q` exactly when the modes `S_(i+2)[r]` of the higher
  Segal--Sugawara states act by the coefficients of `q i` in degree `-r - 1`
  (`TauCeti.CurrentAlgebra.discreteCentralCharacterModules_slCentralCharacter_iff`).
* On a module in the fibre at `q`, the mode of index `r` of the central state `Q(S₂, …, Sₙ)`, for a
  differential polynomial `Q`, acts by the scalar `Res tʳ Q(q) dt`
  (`TauCeti.CurrentAlgebra.vacuumMode_lift_smul_of_slCentralCharacter`). Every central state is of
  this form.

For `sl₂`, with the Segal--Sugawara modes as generators, the first statement is
`TauCeti.CurrentAlgebra.slTwoCriticalModules_iff_slTwoSugawaraMode_smul`.
For other Lie algebras see
`TauCeti.CurrentAlgebra.HasJetSymbols.discreteCentralCharacterModules_centralCharacter_iff`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §4.3 for the center at the critical level, and §10.1 for the categories of modules with a fixed
  central character.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear
open scoped LaurentSeries

-- The coefficientwise algebra structure on Laurent series, as in
-- `TauCeti.CurrentAlgebra.slCentralCharacter_mode_lift`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe v

variable {K : Type*} [Field K] [CharZero K] {m : ℕ}
  {Φ : LinearMap.BilinForm K (sl (Fin (m + 1)) K)} {hΦ : Φ.lieInvariant (sl (Fin (m + 1)) K)}
  {hΦs : Φ.IsSymm} {a : K} (h : (2 * a) • Φ = killingForm K (sl (Fin (m + 1)) K))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The critical fibres of `sl n` in terms of the modes of `S₂, …, Sₙ`**, for `n = m + 1`. A
discrete module lies in the fibre at `q` exactly when every mode `S_(i+2)[r]` acts by the
coefficient of `q i` in degree `-r - 1`. -/
theorem discreteCentralCharacterModules_slCentralCharacter_iff {q : Fin m → K⸨X⸩}
    {M : ModuleCat.{v} Û} (hM : discreteModules Û M) :
    discreteCentralCharacterModules (slCentralCharacter h q) M ↔ ∀ (i : Fin m) (r : ℤ) (x : M),
      vacuumMode r (traceSugawaraVacuum Φ hΦ hΦs a (slProjection K _) (i + 2)) • x =
        algebraMap K Û ((q i).coeff (-r - 1)) • x := by
  let _ : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  rw [discreteCentralCharacterModules_iff, and_iff_right hM,
    centralCharacterModules_iff_of_dense_adjoin (continuous_slCentralCharacter h q)
      (dense_adjoin_range_slCriticalTraceMode h) hM, Set.forall_mem_range, Prod.forall]
  simp

/-- **The modes of all central states on a critical fibre of `sl n`**, for `n = m + 1`. If the
center acts on `M` through the character of `q`, then the mode of index `r` of the central state
`Q(S₂, …, Sₙ)`, for a differential polynomial `Q`, acts by the scalar `Res tʳ Q(q) dt`. -/
theorem vacuumMode_lift_smul_of_slCentralCharacter {q : Fin m → K⸨X⸩} {M : ModuleCat.{v} Û}
    (hM : centralCharacterModules (slCentralCharacter h q) M) (r : ℤ)
    (Q : DifferentialPolynomial K (Fin m)) (x : M) :
    vacuumMode r (DifferentialPolynomial.lift
        (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerDerivation
        (fun i : Fin m ↦ slCriticalState hΦ hΦs h (i + 2)) Q : VacuumModule Φ hΦ hΦs a) • x =
      algebraMap K Û ((DifferentialPolynomial.lift (relativeLaurentSeriesDerivation K K) q Q).coeff
        (-1 - r)) • x := by
  rw [← slCentralCharacter_mode_lift h, ← (centralCharacterModules_iff _ M).1 hM,
    coe_centerModeFamily_mode]

end TauCeti.CurrentAlgebra
