/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Quaternion.Matching.Character
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution.MatrixCoefficientMod
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.EllipticConjugacy
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.NumberTheory.LocalField.EllipticCharacter.NormalizedCoefficient

/-!
# Matching test functions for a cuspidal representation and its quaternionic transfer

Let `D` be a quaternion algebra over a nonarchimedean local field `K` such that `Dˣ` is compact
modulo its centre `Z'`; this holds if `D` is a division algebra
(`TauCeti.compactSpace_units_quotient_center`). Let `ρ` be a smooth finite-dimensional complex
representation of `Dˣ`, and `π` an irreducible complex representation of `GL₂(K)` that is compact
modulo the centre `Z`, with finite-dimensional invariants. Suppose that they satisfy the character
identity `Θ_π(g) = -tr ρ(u)` at matching regular elliptic elements
(`TauCeti.QuaternionAlgebra.HasMatchingCharacter`).

The function `φ(u) = vol(Dˣ ⧸ Z')⁻¹ tr ρ(u⁻¹)` is a test function on `Dˣ`. If `ρ` is irreducible,
then it isolates `ρ`: it has trace one on `ρ`
(`Representation.traceDistributionMod_characterMod_self`) and trace zero on the other irreducible
smooth representations with the same central character
(`Representation.traceDistributionMod_characterMod_eq_zero`). This file shows that `-φ` matches a
test function `f` on `GL₂(K)` that isolates `π` in the same sense. Namely, `f` is a matrix
coefficient of `π` with trace one on `π`, and

`∫_{GL₂(K) ⧸ Z} f(x⁻¹ g x) dx = -∫_{Dˣ ⧸ Z'} φ(x⁻¹ u x) dx`

for all matching `u` and `g` with `g` regular elliptic. The integrals are over the quotients by the
centres, not by the centralizers. At the elements `diag(t₀, t₁)` with `t₀ ≠ t₁`, which match no
element of a division algebra, the orbital integrals of `f` vanish by
`TauCeti.GL2.integral_orbitalMeasure_diagonal_matrixCoefficientMod_eq_zero`.

## Main results

* `TauCeti.QuaternionAlgebra.HasMatchingCharacter.exists_integral_orbitalIntegrand_eq_neg`: the
  existence of `f`.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §15 and §16.
-/

public section

open LocallyConstant Matrix Module Representation TauCeti.HaarMeasureWithValues
  Representation.HasCompactMatrixCoefficientsModCenter _root_.QuaternionAlgebra
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra.HasMatchingCharacter

variable {K V W : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {c₁ c₂ c₃ : K} [TopologicalSpace ℍ[K,c₁,c₂,c₃]]
  [IsTopologicalRing ℍ[K,c₁,c₂,c₃]]
  [CompactSpace (ℍ[K,c₁,c₂,c₃]ˣ ⧸ Subgroup.center ℍ[K,c₁,c₂,c₃]ˣ)]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ ℍ[K,c₁,c₂,c₃]ˣ W} [ρ.IsSmooth]
  {π : Representation ℂ (GL (Fin 2) K) V} [π.HasCompactMatrixCoefficientsModCenter]
  [π.HasFiniteProjectiveInvariants] [π.IsIrreducible]
  {ω : Subgroup.center (GL (Fin 2) K) →* ℂˣ} {ω' : Subgroup.center ℍ[K,c₁,c₂,c₃]ˣ →* ℂˣ}

/-- **Matching test functions for `π` and `ρ`.** Let `D` be a quaternion algebra over `K` whose unit
group is compact modulo its centre `Z'`, and let `ρ` be a smooth finite-dimensional representation
of `Dˣ` and `π` an irreducible representation of `GL₂(K)`, compact modulo the centre `Z`, that
satisfy the character identity. Let `μ` and `μ'` be nonzero Haar measures on `GL₂(K) ⧸ Z` and
`Dˣ ⧸ Z'`. There is a matrix coefficient `f(g) = l(π(g⁻¹) v)` of `π`, with trace `1` on `π`, whose
orbital integrals at the regular elliptic elements `g` are the negatives of the orbital integrals of
`φ(u) = μ'(Dˣ ⧸ Z')⁻¹ tr ρ(u⁻¹)` at the elements `u` matching `g`. -/
theorem exists_integral_orbitalIntegrand_eq_neg {hG : HasCofinalUnitProOrder ℂ (GL (Fin 2) K)}
    (h : HasMatchingCharacter ρ π hG)
    (hπ : ∀ (z : Subgroup.center (GL (Fin 2) K)) v, π z v = ω z • v)
    (hρ : ∀ (z : Subgroup.center ℍ[K,c₁,c₂,c₃]ˣ) w, ρ z w = ω' z • w)
    {μ : HaarMeasureWithValues ℂ (GL (Fin 2) K ⧸ Subgroup.center (GL (Fin 2) K))} (hμ : μ ≠ 0)
    {μ' : HaarMeasureWithValues ℂ (ℍ[K,c₁,c₂,c₃]ˣ ⧸ Subgroup.center ℍ[K,c₁,c₂,c₃]ˣ)}
    (hμ' : μ' ≠ 0) :
    ∃ (l : π.dual.smoothVectors.toSubmodule) (v : V),
      π.traceDistributionMod hπ hG (π.matrixCoefficientMod hπ l v) μ = 1 ∧
      ∀ (u : ℍ[K,c₁,c₂,c₃]ˣ) (g : GL (Fin 2) K) (_ : IsMatching (u : ℍ[K,c₁,c₂,c₃]) g.val)
        (hg : Irreducible g.val.charpoly) (_ : g.val.charpoly.Separable),
        μ.integral (compactlySupportedMod.orbitalIntegrand g
            (QuotientGroup.tendsto_mk_conj_of_tendsto_prod
              (tendsto_mk_conj_cocompact_of_irreducible_charpoly hg))
            (π.matrixCoefficientMod hπ l v)) =
          -μ'.integral (compactlySupportedMod.orbitalIntegrand u
            (QuotientGroup.tendsto_mk_conj_of_compactSpace u)
            ((μ' ⊤)⁻¹ • ρ.characterMod hρ)) := by
  have hm : μ' ⊤ ≠ 0 := apply_top_ne_zero (hasUnitProOrder_of_algebra ℂ) hμ'
  obtain ⟨l, v, h1, hlv⟩ := exists_traceDistributionMod_matrixCoefficientMod_eq_one hπ hG hμ
  refine ⟨l, v, h1, fun u g hug hg hs ↦ ?_⟩
  have hinv := hasMatchingCharacter_iff.1 h u⁻¹ g⁻¹ hug.inv
    (GeneralLinearGroup.irreducible_charpoly_inv_fin_two hg)
    (GeneralLinearGroup.separable_charpoly_inv hs)
  rw [hlv g hg _ hinv, map_smul, map_smul,
    integral_orbitalIntegrand_characterMod, smul_eq_mul, inv_mul_cancel_left₀ hm,
    LinearMap.projectiveTrace_eq_trace]

end TauCeti.QuaternionAlgebra.HasMatchingCharacter
