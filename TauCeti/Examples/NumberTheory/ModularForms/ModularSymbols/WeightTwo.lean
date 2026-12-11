/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Map
public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex

/-!
# Checks for weight-two boundary periods at level eleven

In weight two a period of a cusp form on `Γ₁(N)` vanishes on `(D - γ D) ⊗ P` for every
`γ ∈ Γ₁(N)`, since the coefficient module `Sym⁰` is trivial
(`TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`). The check takes the
nonzero cusp form `f = η(z)² η(11 z)²` of weight two on `Γ₁(11)`, for which `2 ⟨f, f⟩` is positive.
So `2 ⟨f, f⟩` is not a scalar multiple of a weight-two boundary period of `f`, and no identity of
that shape expresses the Petersson norm of `f`.

Here `⟨f, f⟩` is the Petersson product of level eleven, `CuspForm.peterssonInnerCosets`: the
integral of `|f(τ)|² (Im τ)²` over `Γ₁(11) \ ℍ`, taken as a sum over the cosets of
`Γ₁(11)·{±I}` in `SL(2, ℤ)` of integrals over translates of the fundamental domain `𝒟` of
`SL(2, ℤ)`. It is not divided by the volume of `Γ₁(11) \ ℍ`, which does not change its sign. The
level-one pairing `CuspForm.peterssonInnerFd` integrates over `𝒟` alone and is not used here.

## Main results

* `exists_etaQuotient_eleven_two_mul_peterssonInnerCosets_ne_mul_boundaryPeriod`: the cusp form
  `f` of weight two on `Γ₁(11)` whose function is `η(z)² η(11 z)²` has `0 < 2 ⟨f, f⟩`, and
  `2 ⟨f, f⟩` is not `c` times the period of `f` on `(D - γ D) ⊗ P` for any `c ∈ ℂ` and
  `γ ∈ Γ₁(11)`.
-/

public section

open CongruenceSubgroup CuspForm Matrix.SpecialLinearGroup MvPolynomial Representation
  TauCeti.ModularForm TauCeti.ModularSymbols TensorProduct
open scoped ComplexOrder MatrixGroups

namespace TauCeti.Examples.WeightTwoBoundaryPeriod

-- For every `N`, a weight-two period of a cusp form on `Γ₁(N)` vanishes on `(D - γ D) ⊗ P` for
-- `γ ∈ Γ₁(N)`.
example (N : ℕ) [NeZero N] (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma1 N) (D : degreeZero ℤ) (P : homogeneousSubmodule (Fin 2) ℤ 0) :
    periodMap ℤ (Gamma1 N) (by norm_num) f
      (Coinvariants.mk _ ((D - degreeZeroRep ℤ γ D) ⊗ₜ P)) = 0 :=
  periodMap_mk_sub_degreeZeroRep_tmul_eq_zero _ f hγ D P

/-- **`2 ⟨f, f⟩` is not a multiple of a weight-two boundary period at level eleven.** The eta
quotient `η(z)² η(11 z)²` is a cusp form `f` of weight two on `Γ₁(11)`
(`TauCeti.ModularForm.etaQuotientCuspForm`: the exponents sum to `2 · 2` and both congruence sums
are `2 + 22 = 24`). It does not vanish on the upper half-plane, so `2 ⟨f, f⟩` is a positive real
number (`CuspForm.peterssonInnerCosets_definite`), while the period of `f` on `(D - γ D) ⊗ P` is
zero for every `γ ∈ Γ₁(11)` (`TauCeti.ModularSymbols.periodMap_mk_sub_degreeZeroRep_tmul_eq_zero`).

The pairing is the Petersson product of level eleven, `CuspForm.peterssonInnerCosets`, an integral
over `Γ₁(11) \ ℍ`, not the level-one pairing `CuspForm.peterssonInnerFd` over `𝒟`. -/
theorem exists_etaQuotient_eleven_two_mul_peterssonInnerCosets_ne_mul_boundaryPeriod :
    ∃ f : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2,
      ⇑f = (fun τ : UpperHalfPlane ↦ etaQuotient 11 (fun _ ↦ 2) τ) ∧
        0 < 2 * peterssonInnerCosets f f ∧
        ∀ (c : ℂ) {γ : SL(2, ℤ)}, γ ∈ Gamma1 11 →
          ∀ (D : degreeZero ℤ) (P : homogeneousSubmodule (Fin 2) ℤ 0),
            2 * peterssonInnerCosets f f ≠
              c * periodMap ℤ (Gamma1 11) (by norm_num) f
                (Coinvariants.mk _ ((D - degreeZeroRep ℤ γ D) ⊗ₜ P)) := by
  have hdiv : (11 : ℕ).divisors = {1, 11} := by decide
  let f : CuspForm ((Gamma1 11).map (mapGL ℝ)) 2 :=
    etaQuotientCuspForm 11 (fun _ ↦ 2) 2 (by rw [hdiv]; decide) (by rw [hdiv]; decide)
      (by rw [hdiv]; decide) (by
        simp only [hdiv, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
          etaQuotientOrder_def, Finset.sum_pair (show (1 : ℕ) ≠ 11 by decide)]
        norm_num)
  have hf : peterssonInnerCosets f f ≠ 0 := fun h ↦
    etaQuotient_ne_zero 11 (fun _ ↦ 2) UpperHalfPlane.I.im_pos <| by
      simpa [f] using DFunLike.congr_fun (peterssonInnerCosets_definite f h) UpperHalfPlane.I
  have him := peterssonInnerCosets_self_im f
  have hre : 0 < (peterssonInnerCosets f f).re :=
    (peterssonInnerCosets_self_re_nonneg f).lt_of_ne fun h ↦ hf (Complex.ext h.symm him)
  have hpos : 0 < 2 * peterssonInnerCosets f f :=
    mul_pos (by norm_num) (Complex.lt_def.mpr ⟨hre, him.symm⟩)
  refine ⟨f, coe_etaQuotientCuspForm .., hpos, fun c γ hγ D P ↦ ?_⟩
  rw [periodMap_mk_sub_degreeZeroRep_tmul_eq_zero _ f hγ D P, mul_zero]
  exact hpos.ne'

end TauCeti.Examples.WeightTwoBoundaryPeriod
