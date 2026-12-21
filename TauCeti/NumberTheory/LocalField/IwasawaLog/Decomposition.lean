/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import TauCeti.NumberTheory.LocalField.FiniteExtension.PadicNorm
public import TauCeti.NumberTheory.Padics.IwasawaLog
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup

/-!
# Iwasawa decomposition in algebraic extensions of `ℚ_[p]`

In a finite normed extension of `ℚ_[p]`, a positive power of each nonzero element can be
written as an integer power of `p` times a principal unit. The valuative decomposition is
`TauCeti.exists_forall_pow_eq_mem_unitFiltration_mul_zpow`, and the principal units are those
at distance strictly less than one from `1`. This is the decomposition used to define the
Iwasawa logarithm.

## Main results

* `TauCeti.hasIwasawaDecomposition_of_isAlgebraic` and
  `TauCeti.hasIwasawaDecomposition_completion_of_isAlgebraic`: the decomposition for arbitrary
  algebraic extensions and their completions.
* `TauCeti.IsIwasawaLog.map_algHom_of_finiteDimensional`: restriction to finite extensions.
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
  have hnormalized : x ^ N * (p : K) ^ (-m) = (u : K) := by
    rw [heq, mul_assoc, ← zpow_add₀ hp]
    simp
  refine ⟨N, Nat.pos_of_ne_zero hN, m, ?_⟩
  rw [hnormalized, hnorm, ← padicNormedField_norm_def (K := K) (p := p)]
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

open IntermediateField in
/-- Each element of an algebraic extension of the p-adics already has an admissible pair
in the finite extension it generates. -/
theorem hasIwasawaDecomposition_of_isAlgebraic (p : ℕ) [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    HasIwasawaDecomposition p K := by
  refine hasIwasawaDecomposition_iff.mpr fun x hx ↦ ?_
  let F := ℚ_[p]⟮x⟯
  have : FiniteDimensional ℚ_[p] F := adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let y : F := ⟨x, mem_adjoin_simple_self _ _⟩
  have hy : y ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  obtain ⟨N, hN, m, hm⟩ := hasIwasawaDecomposition_iff.mp
    (hasIwasawaDecomposition_finiteDimensional p F) y hy
  refine ⟨N, hN, m, ?_⟩
  -- The norm on the intermediate field is induced by its inclusion into K.
  have hnorm (z : F) : ‖z‖ = ‖F.val z‖ := rfl
  rw [hnorm, map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hm
  exact hm

open UniformSpace in
/-- The completion of any algebraic extension of the p-adics has the Iwasawa decomposition. -/
theorem hasIwasawaDecomposition_completion_of_isAlgebraic (p : ℕ) [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    HasIwasawaDecomposition p (Completion K) := by
  have : IsUltrametricDist (Completion K) := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  exact (hasIwasawaDecomposition_of_isAlgebraic p K).of_denseRange
    Completion.coeRingHom Completion.continuous_coeRingHom Completion.denseRange_coe

/-- A finite normed extension of the p-adics has a unique normalized Iwasawa logarithm. -/
theorem existsUnique_isIwasawaLog_of_finiteDimensional (p : ℕ) [Fact p.Prime] (K : Type*)
    [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] :
    ∃! L : K → K, IsIwasawaLog p L := by
  have := FiniteDimensional.completeSpace ℚ_[p] K
  exact existsUnique_isIwasawaLog (hasIwasawaDecomposition_finiteDimensional p K)

/-- An Iwasawa logarithm restricts along any p-adic embedding of a finite extension to
the intrinsic logarithm of that extension. In particular it preserves the embedded field. -/
theorem IsIwasawaLog.map_algHom_of_finiteDimensional {p : ℕ} [Fact p.Prime]
    {K E : Type*} [NormedField K] [NormedField E] [NormedAlgebra ℚ_[p] K]
    [NormedAlgebra ℚ_[p] E] [FiniteDimensional ℚ_[p] K] {L : E → E}
    (hL : IsIwasawaLog p L) (f : K →ₐ[ℚ_[p]] E) (x : K) :
    f (localIwasawaLog p K x) = L (f x) := by
  have := FiniteDimensional.completeSpace ℚ_[p] K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hK := hasIwasawaDecomposition_finiteDimensional p K
  exact (isIwasawaLog_localIwasawaLog hK).map_of_continuous hL hK f
    f.toLinearMap.continuous_of_finiteDimensional x

open IntermediateField in
/-- The logarithm of an algebraic element belongs to the field it generates.
Consequently the logarithm preserves every algebraic intermediate field. -/
theorem IsIwasawaLog.map_mem_adjoin_simple {p : ℕ} [Fact p.Prime]
    {E : Type*} [NormedField E] [NormedAlgebra ℚ_[p] E] {L : E → E}
    (hL : IsIwasawaLog p L) {x : E} (hx : IsAlgebraic ℚ_[p] x) : L x ∈ ℚ_[p]⟮x⟯ := by
  let F := ℚ_[p]⟮x⟯
  have : FiniteDimensional ℚ_[p] F := adjoin.finiteDimensional hx.isIntegral
  let y : F := ⟨x, mem_adjoin_simple_self _ _⟩
  have hy : F.val y = x := rfl
  have he := hL.map_algHom_of_finiteDimensional F.val y
  rw [hy] at he
  rw [← he]
  exact (localIwasawaLog p F y).property

end TauCeti
