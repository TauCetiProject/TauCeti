/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
public import TauCeti.NumberTheory.Padics.IwasawaLog
import TauCeti.NumberTheory.LocalField.FiniteExtension.Basic
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup

/-!
# Iwasawa decomposition in finite extensions of `ℚ_[p]`

In a finite normed extension of `ℚ_[p]`, a positive power of each nonzero element can be
written as an integer power of `p` times a principal unit. The valuative decomposition is
`TauCeti.exists_forall_pow_eq_mem_unitFiltration_mul_zpow`, and the principal units are those
at distance strictly less than one from `1`. This is the decomposition used to define the
Iwasawa logarithm.

## Main results

* `TauCeti.hasIwasawaDecomposition_finiteDimensional`: the decomposition for a finite
  normed extension of `ℚ_[p]`.
* `TauCeti.hasIwasawaDecomposition_finitePadicExtension`: the decomposition for the
  spectral norm on a local field presented as a finite extension of `ℚ_[p]`.
-/

public section

open ValuativeRel

namespace TauCeti

/-- Every finite-dimensional normed field extension of `ℚ_[p]` has the Iwasawa decomposition
for its given norm. -/
theorem hasIwasawaDecomposition_finiteDimensional (p : ℕ) [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    HasIwasawaDecomposition p K := by
  have : Nontrivial ℚ_[p] := (Padic.normedField p).toField.toNontrivial
  have : Algebra.IsAlgebraic ℚ_[p] K := Algebra.IsAlgebraic.of_finite ℚ_[p] K
  have hnorm (x : K) : ‖x‖ = @norm K (algebraicExtensionNormedField ℚ_[p] K).toNorm x :=
    norm_eq_algebraicExtensionNormedField_norm_padic x
  let _ := algebraicExtensionValuativeRel ℚ_[p] K
  let _ := algebraicExtensionNormedFieldTopology ℚ_[p] K
  have := finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have := algebraicExtension_valuativeExtension ℚ_[p] K
  let _ := FinitePadicExtension.ofInstances K p
  have hp : (p : K) ≠ 0 := NeZero.ne _
  have hval : normalizedValuation K (Units.mk0 (p : K) hp) ≠ 1 :=
    (normalizedValuation_eq_one_iff _).not.mpr (valuation_residuePrime_lt_one K p).ne
  obtain ⟨N, hN, hpow⟩ := exists_forall_pow_eq_mem_unitFiltration_mul_zpow 1 hval
  refine hasIwasawaDecomposition_iff.mpr fun x hx ↦ ?_
  obtain ⟨u, hu, m, hm⟩ := hpow (Units.mk0 x hx)
  have heq : x ^ N = (u : K) * (p : K) ^ m := by
    simpa using congrArg (Units.val : Kˣ → K) hm
  refine ⟨N, Nat.pos_of_ne_zero hN, m, ?_⟩
  rw [heq, mul_assoc, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, mul_one, hnorm,
    ← padicNormedField_norm_def (K := K) (p := p)]
  exact (mem_unitFiltration_one_iff_padicNormedField_norm_sub_one_lt_one p u).mp hu

/-- A finite compatible extension of `ℚ_[p]`, endowed with its spectral norm, has the Iwasawa
decomposition. -/
theorem hasIwasawaDecomposition_finitePadicExtension (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]
    [FinitePadicExtension K p] :
    letI := padicNormedField K p
    HasIwasawaDecomposition p K := by
  let _ := padicNormedField K p
  let _ := padicNormedAlgebra K p
  exact hasIwasawaDecomposition_finiteDimensional p K

end TauCeti
