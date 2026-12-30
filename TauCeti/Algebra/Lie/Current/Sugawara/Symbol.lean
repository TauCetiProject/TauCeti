/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Basic
public import TauCeti.Algebra.Lie.Current.Vacuum.Grading
public import TauCeti.Algebra.Lie.Current.Vacuum.Symbol
public import TauCeti.Algebra.Lie.Killing.SymmetricAlgebra
import TauCeti.Algebra.Lie.Current.Sugawara.Vacuum.Field
import TauCeti.Algebra.Lie.Current.Vacuum.Mode.Symbol

/-!
# The symbols of the Segal--Sugawara vector and its modes

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form, let
`V` be the vacuum module and `Û = lim_N U / I_N` the completed enveloping algebra of the residue
central extension `ĝ` of an invariant symmetric form on `L` at a central value.

The Segal--Sugawara vector `S₋₂|0⟩ = ∑ᵢ (xᵢ)₋₁ (yᵢ)₋₁|0⟩`, for Killing-dual bases `xᵢ`, `yᵢ` of `L`
(`TauCeti.CurrentAlgebra.sugawaraVacuum`), has conformal weight two, and its symbol is the quadratic
Casimir element `Ω = ∑ᵢ xᵢ yᵢ` of `S(L)`, evaluated at the origin of the arcs of `L*`. The
Segal--Sugawara modes `Sₙ ∈ Û` (`TauCeti.CurrentAlgebra.sugawaraMode`) are the modes of this vector.
So by the general description of the symbols of modes
(`TauCeti.CurrentAlgebra.HasVacuumSymbol.exists_symbol_vacuumMode_of_jetCoord`) the symbol of `Sₙ`
in `U / I_N`, for `n ≤ 2 N - 2`, is the jet coordinate of order `2 N - 2 - n` of `Ω`.

These statements hold at every level and central value, over every field.

## Main results

* `TauCeti.CurrentAlgebra.hasVacuumSymbol_sugawaraVacuum`: the symbol of `S₋₂|0⟩` is `Ω`.
* `TauCeti.CurrentAlgebra.sugawaraVacuum_mem_vacuumDegreePiece`: `S₋₂|0⟩` has conformal weight two.
* `TauCeti.CurrentAlgebra.exists_symbol_sugawaraMode_eq_jetCoord`: for `n ≤ 2 N - 2` the symbol of
  `Sₙ` in `U / I_N` is the jet coordinate `Ω⁽²ᴺ⁻²⁻ⁿ⁾`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge University Press, 2007, §3.2
  for the Segal--Sugawara modes, and §3.3 and §4.3.2 for their symbols.
-/

public section

noncomputable section

open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

namespace TauCeti.CurrentAlgebra

open HasseSchmidtAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "E" => LieAlgebra.ofTwoCocycle c
local notation "B" => orderExtensionLieSubalgebra Φ hΦ hΦs

/-- **The Segal--Sugawara vector `S₋₂|0⟩` has conformal weight two**, at every level and central
value and in every characteristic. -/
theorem sugawaraVacuum_mem_vacuumDegreePiece :
    sugawaraVacuum Φ hΦ hΦs a ∈ vacuumDegreePiece Φ hΦ hΦs a 2 := by
  rw [sugawaraVacuum_eq_sum (Module.finBasis K L)]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [mul_smul]
  simpa using envelopingι_single_smul_mem_vacuumDegreePiece Φ hΦ hΦs a 0 1 _
    (envelopingι_single_smul_vacuum_mem_vacuumDegreePiece Φ hΦ hΦs a 0 _)

/-- **The symbol of the quadratic Segal--Sugawara state** `S₋₂|0⟩` in degree two is the quadratic
Casimir element of `S(L)`, evaluated at the origin of the arcs of `L*`, at every level and central
value. -/
theorem hasVacuumSymbol_sugawaraVacuum :
    HasVacuumSymbol Φ hΦ hΦs a 2 (sugawaraVacuum Φ hΦ hΦs a)
      (jetCoord K ⊤ (symmetricCasimir K L) 0) := by
  rw [sugawaraVacuum_eq_sum (Module.finBasis K L), symmetricCasimir_eq_sum (Module.finBasis K L),
    ← universalDerivation_apply, map_sum]
  refine .sum _ fun i _ ↦ ?_
  rw [mul_smul]
  simpa [jetCoord_mul] using ((HasVacuumSymbol.vacuum Φ hΦ hΦs a).envelopingι_smul
    (killingDualBasis (Module.finBasis K L) i) (m := -1) (by norm_num)).envelopingι_smul
      (Module.finBasis K L i) (m := -1) (by norm_num)

/-- **The symbols of the Segal--Sugawara modes.** For `n ≤ 2 N - 2` the mode `Sₙ` is represented in
`U / I_N` by an element of `U(ĝ)` of filtration degree two whose symbol, read in the arc algebra of
`S(L)`, is the jet coordinate `Ω⁽²ᴺ⁻²⁻ⁿ⁾` of the quadratic Casimir element `Ω`. -/
theorem exists_symbol_sugawaraMode_eq_jetCoord {n : ℤ} {N : ℕ} (hn : n ≤ 2 * N - 2) :
    ∃ w : pbwFiltration K E 2,
      sugawaraMode Φ hΦ hΦs a n - toCompletedEnveloping Φ hΦ hΦs a
          (CentralQuotient.mk (centralElement c) a w) ∈ completedOrderLeftIdeal Φ hΦ hΦs a N ∧
        orderExtensionArcEquiv Φ hΦ hΦs N
            (SymmetricAlgebra.map K (B N).toSubmodule.mkQ (pbwSymbol K E 2 w)) =
          jetCoord K ⊤ (symmetricCasimir K L) (2 * N - 2 - n).toNat := by
  obtain ⟨w, hw, hs⟩ :=
    (hasVacuumSymbol_sugawaraVacuum Φ hΦ hΦs a).exists_symbol_vacuumMode_of_jetCoord
      (N := N) (m := n + 1) (by push_cast; omega)
  rw [vacuumMode_sugawaraVacuum] at hw
  refine ⟨w, hw, hs.trans (congrArg _ ?_)⟩
  push_cast
  omega

end TauCeti.CurrentAlgebra
