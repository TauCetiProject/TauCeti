/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Trace
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CuspidalType.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Cuspidal types of principal congruence subgroups

Let `O` be a valuation subring of a field `K`, `I` an ideal of `O` and
`K(I) = ker(GL N O → GL N (O ⧸ I))` the principal congruence subgroup of level `I`. When
`O ⧸ I ^ 2` is finite and `I ^ 2 < I`, the group `K(I)` has a cuspidal type relative to `K`
(`TauCeti.IsCuspidalType`) with values in `ℂˣ` that is trivial on `K(I ^ 2)`. For the ring of
integers `𝒪` of a nonarchimedean local field, with uniformizer `ϖ`, and `I = (ϖ)`, this is a
cuspidal type of `1 + ϖ M_N(𝒪)` trivial on `1 + ϖ ^ 2 M_N(𝒪)`.

The character is `k ↦ ψ (tr (b * (k - 1)))`, for a matrix `b` whose reduction modulo the maximal
ideal of `O` has irreducible characteristic polynomial and a character `ψ` of the finite group
`O ⧸ I ^ 2` that is nontrivial at some `a ∈ I \ I ^ 2`. By
`ValuationSubring.exists_cuspidal_congruence_hom` it is nontrivial on the elements
`1 + ε * Y * (1 - ε)` of `K(I)` for every nonzero singular matrix `ε`, in particular for every
idempotent `ε ≠ 0, 1`.

## Main results

* `ValuationSubring.exists_isCuspidalType`: for a valuation subring `O` and an ideal `I` with
  `I ^ 2 < I` and `O ⧸ I ^ 2` finite, `K(I)` has a cuspidal type with values in `ℂˣ` that is
  trivial on `K(I ^ 2)`.

## References

* C. J. Bushnell and P. C. Kutzko, *The admissible dual of `GL(N)` via compact open subgroups*,
  Annals of Mathematics Studies 129 (1993), Chapter 1, for the characters `ψ_b` of congruence
  subgroups attached to strata.
* L. Alpöge and L. Sernau, Lean formalization of the generalized Riemann hypothesis for Dirichlet
  `L`-functions (`Lib/GaloisRep/Main/CuspidalTypes.lean`, `New.Variety.exists_isCuspidalType`),
  <https://github.com/lsernau/grh-lean> (Apache 2.0), for the statement.
-/

public section

open Matrix

namespace ValuationSubring

/-- **Existence of cuspidal types.** Let `O` be a valuation subring of a field `K` and `I` an
ideal of `O` with `I ^ 2 < I` and `O ⧸ I ^ 2` finite. The principal congruence subgroup
`ker(GL N O → GL N (O ⧸ I))` has a cuspidal type relative to `K` with values in `ℂˣ` that is
trivial on the principal congruence subgroup of level `I ^ 2`. -/
theorem exists_isCuspidalType {K : Type*} [Field K] (O : ValuationSubring K) {I : Ideal O}
    [Finite (O ⧸ I ^ 2)] (hI : I ^ 2 < I) (N : ℕ) :
    ∃ θ : (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk I)).ker →* ℂˣ,
      TauCeti.IsCuspidalType K θ ∧ ∀ g, g.val ∈
        (GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk (I ^ 2))).ker → θ g = 1 := by
  obtain _ | N := N
  · refine ⟨1, TauCeti.isCuspidalType_iff.mpr fun ε _ h₀ _ ↦ ?_, fun _ _ ↦ rfl⟩
    exact absurd (Matrix.ext fun i ↦ Fin.elim0 i) h₀
  -- The residue field is a quotient of `O ⧸ I ^ 2`, as `I ≠ ⊤`.
  have hI𝔪 : I ^ 2 ≤ IsLocalRing.maximalIdeal O := (Ideal.pow_le_self two_ne_zero).trans
    (IsLocalRing.le_maximalIdeal fun h ↦ hI.ne (by rw [h, Ideal.top_pow]))
  have : Finite (IsLocalRing.ResidueField O) :=
    Finite.of_surjective _ (Ideal.Quotient.factor_surjective hI𝔪)
  -- A character `ψ` of the finite group `O ⧸ I ^ 2` that is nontrivial at some `a ∈ I \ I ^ 2`,
  -- read as an additive homomorphism `u` to `Additive ℂˣ`.
  obtain ⟨a, ha, ha₂⟩ := exists_mem_notMem_of_lt hI
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := Ideal.Quotient.mk (I ^ 2) a)).mpr
    (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  let u : O ⧸ I ^ 2 →+ Additive ℂˣ := MonoidHom.toAdditiveRight ψ.toMonoidHom.toHomUnits
  obtain ⟨θ, hθ₂, hθ⟩ := O.exists_cuspidal_congruence_hom I ha u
    (by simpa [u, ← Units.val_eq_one] using hψ) (N + 1)
  refine ⟨(MulEquiv.multiplicativeAdditive ℂˣ : Multiplicative (Additive ℂˣ) →* ℂˣ).comp θ,
    (TauCeti.isCuspidalType_comp_iff (MulEquiv.injective _)).mpr
      (TauCeti.isCuspidalType_iff.mpr fun ε hε h₀ h₁ ↦ ?_),
    fun g hg ↦ by rw [MonoidHom.comp_apply, hθ₂ g hg, map_one]⟩
  -- An idempotent `ε ≠ 1` is not a unit.
  obtain ⟨g, Y, hY, hg⟩ := hθ ε h₀ fun hu ↦ h₁ ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp hε)
  refine ⟨g, ⟨Y, ?_⟩, hg⟩
  rw [← hY]
  ext i j
  rw [Matrix.map_apply, GeneralLinearGroup.map_apply, algebraMap_apply, coe_subtype]

end ValuationSubring
