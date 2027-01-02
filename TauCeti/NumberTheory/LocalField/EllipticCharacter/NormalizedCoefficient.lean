/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.MatrixCoefficientInvMod
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.EllipticConjugacy
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.NumberTheory.LocalField.EllipticCharacter
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Pseudo-coefficients of the cuspidal representations of `GL n K`

Let `K` be a nonarchimedean local field, `G = GL n K` with centre `Z`, and `π` an irreducible
complex representation of `G` with central character `ω` that has finite-dimensional invariants and
is compact modulo the centre. Let `μ` be a nonzero Haar measure on `G ⧸ Z`. This file shows that a
suitable matrix coefficient `f(g) = l(π(g⁻¹) v)` is a pseudo-coefficient of `π`:

* `tr π(f) = 1`;
* at every `g ∈ G` with irreducible characteristic polynomial, the orbital integral
  `∫_{G ⧸ Z} f(x⁻¹ g x) dμ` is the value `Θ_π(g⁻¹)` of the character of `π`.

As a matrix coefficient of `π`, `f` has trace zero on the other irreducible admissible
representations with central character `ω`
(`Representation.traceDistributionMod_matrixCoefficientInvMod_eq_zero`). The character has a value
at every such `g⁻¹`, by
`hasCharacterValueAt_finsum_matrixCoefficient_of_irreducible_charpoly` in the namespace
`Representation.HasCompactMatrixCoefficientsModCenter`.

## Main results

* `exists_traceDistributionMod_matrixCoefficientInvMod_eq_one`, in the namespace
  `Representation.HasCompactMatrixCoefficientsModCenter`: the existence of `l` and `v`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §7 and §15.
* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer, 1970.
-/

public section

open Filter LocallyConstant Matrix Module TauCeti TauCeti.HaarMeasureWithValues

namespace Representation.HasCompactMatrixCoefficientsModCenter

variable {n K V : Type*} [Fintype n] [DecidableEq n] [Field K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL n K) V} [π.HasCompactMatrixCoefficientsModCenter]
  [π.HasFiniteProjectiveInvariants] [π.IsIrreducible]
  {ω : Subgroup.center (GL n K) →* ℂˣ}

/-- **Cuspidal representations of `GL n K` have pseudo-coefficients.** Let `π` be an irreducible
complex representation of `GL n K` with central character `ω` that has finite-dimensional invariants
and is compact modulo the centre `Z`, and let `μ` be a nonzero Haar measure on `GL n K ⧸ Z`. There
are a smooth linear form `l` and a vector `v` such that the test function `f(g) = l(π(g⁻¹) v)` has
trace `1` on `π` and, at every `g` with irreducible characteristic polynomial, its orbital integral
`∫ f(x⁻¹ g x) dμ` over `GL n K ⧸ Z` is the value of the character of `π` at `g⁻¹`. -/
theorem exists_traceDistributionMod_matrixCoefficientInvMod_eq_one
    (hπ : ∀ (z : Subgroup.center (GL n K)) v, π z v = ω z • v)
    (hG : HasCofinalUnitProOrder ℂ (GL n K))
    {μ : HaarMeasureWithValues ℂ (GL n K ⧸ Subgroup.center (GL n K))} (hμ : μ ≠ 0) :
    ∃ (l : π.dual.smoothVectors.toSubmodule) (v : V),
      π.traceDistributionMod hπ hG (π.matrixCoefficientInvMod hπ l v) μ = 1 ∧
      ∀ (g : GL n K) (hg : Irreducible g.val.charpoly) (c : ℂ), π.HasCharacterValueAt hG g⁻¹ c →
        μ.integral (compactlySupportedMod.orbitalIntegrand g
          (QuotientGroup.tendsto_mk_conj_cocompact_of_tendsto_prod
            (tendsto_mk_conj_cocompact_of_irreducible_charpoly hg))
          (π.matrixCoefficientInvMod hπ l v)) = c := by
  have : π.IsAdmissible := HasFiniteProjectiveInvariants.isAdmissible
  have : Nontrivial V := IsIrreducible.nontrivial (ρ := π) inferInstance
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨U₀, hU₀, hA, -⟩ := hG.exists_le ⊤
  obtain ⟨l, hl⟩ := π.exists_smoothDual_apply_ne_zero hU₀ hA hw
  obtain ⟨H, v, hZ, _, hlv, hv⟩ := exists_openSubgroup_forall_finsum_smul_eq l.property
    fun h ↦ hl (by simp [h])
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hw (by simpa using (hv w).symm)
  have hH : IsCompact (Subgroup.quotientOpenSubgroup (Subgroup.center (GL n K)) H :
      Set (GL n K ⧸ Subgroup.center (GL n K))) := by
    have := (Subgroup.quotientSubgroupOfEquivMapOfLe hZ).toHomeomorph.compactSpace
    rw [← OpenSubgroup.coe_toSubgroup, Subgroup.toSubgroup_quotientOpenSubgroup]
    exact isCompact_iff_compactSpace.2 this
  have hm := apply_toCompactOpens_ne_zero hH (hH.hasUnitProOrder_of_algebra ℂ) hμ
  set m := μ ((Subgroup.quotientOpenSubgroup (Subgroup.center (GL n K)) H).toCompactOpens hH)
  refine ⟨l, m⁻¹ • v, ?_, fun g hg c hc ↦ ?_⟩
  · have hEnd := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible (ρ := π)
      ⟨U₀, hU₀⟩).surjective
    rw [map_smul, map_smul, LinearMap.smul_apply, traceDistributionMod_matrixCoefficientInvMod_self
      hπ hG μ hEnd H hZ hH l hv0 hlv (hv v), smul_eq_mul, inv_mul_cancel₀ hm]
  · rw [map_smul, map_smul, map_smul,
      integral_orbitalIntegrand_matrixCoefficientInvMod hπ hG μ H hZ hH l hlv hv
        (tendsto_mk_conj_cocompact_of_irreducible_charpoly hg) hc, smul_eq_mul,
      inv_mul_cancel_left₀ hm]

end Representation.HasCompactMatrixCoefficientsModCenter
