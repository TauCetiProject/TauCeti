/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.LatticeIndex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn.RankOne
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The vacuum sum at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. For a finite place `w` of `E` let `K_w` be the level at
`{w, conj w}` (`TauCeti.finiteAdelicUnitaryGroup.integralOn`). This file sums over `G_f/K_w` the
moduli `[L : L ∩ g⁻¹L] ^ (-M/2)` of the vacuum coefficients
(`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm`), where `L = Ô`.

If `conj w = w` there is one coset
(`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top_of_conjPlace_eq`), and the sum is `1`. If
`conj w ≠ w`, the cosets are represented by the elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, for a uniformizer
`ϖ` at `w` (`TauCeti.finiteAdelicUnitaryGroup.mk_ofSplitPlace_scalar_zpow_bijective`), and the
lattice index of `ι_w(ϖ ^ z)` is `q_w ^ |z|`
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_scalar_zpow`). The sum is then a
geometric series in both directions, with value `(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq` and
  `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_ne`: the sums of
  the moduli over `G_f/K_w`.

## Attribution

Adapted from `New.vacuumCoeff_ofSplitPlace_uniformizer_zpow` and
`New.exists_hasSum_vacuumCoeff_at_place` in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There
the sum is that of the vacuum coefficients themselves, which carry a character of `U(1)`; here it is
that of their moduli.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Unique ι] {w : HeightOneSpectrum (𝓞 E)}

/-- **The sum of the moduli at a place fixed by conjugation.** In rank one, if `conj w = w`, the
moduli of the vacuum coefficients have sum `1` over the cosets of the level at `{w, conj w}`: there
is one coset. -/
theorem hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq (hw : w.conjPlace = w) (M : ℕ) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      vacuumCoeffNorm M (cosetRep q)) 1 := by
  let q₀ : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} :=
    (1 : finiteAdelicUnitaryGroup E ι)
  have hq (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) : q = q₀ := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    rw [QuotientGroup.eq, integralOn_pair_eq_top_of_conjPlace_eq hw]
    exact Subgroup.mem_top _
  have h1 : vacuumCoeffNorm M (cosetRep q₀) = 1 :=
    vacuumCoeffNorm_eq_one_of_mem_integralAdelicUnitaryGroup
      ((cosetRep_mem_integralAdelicUnitaryGroup_iff q₀).2 rfl) M
  rw [← h1]
  exact hasSum_single q₀ fun q h ↦ absurd (hq q) h

/-- **The sum of the moduli at a split place.** In rank one, if `conj w ≠ w` and `M ≠ 0`, the moduli
`[L : L ∩ g⁻¹L] ^ (-M/2)` of the vacuum coefficients have sum
`(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2` over the cosets of the level at `{w, conj w}`. -/
theorem hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_ne (hw : w.conjPlace ≠ w) {M : ℕ}
    (hM : M ≠ 0) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
        vacuumCoeffNorm M (cosetRep q))
      ((1 - (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ))) /
        (1 - (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ) / 2)) ^ 2) := by
  set r : ℝ := (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ) / 2)
  have hq : (1 : ℝ) < w.asIdeal.absNorm := mod_cast Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq
    (by have : (0 : ℝ) < M := mod_cast Nat.pos_of_ne_zero hM; linarith)
  have hr2 : (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ)) = r ^ 2 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  obtain ⟨ϖ, hϖ⟩ := w.exists_unit_valued_eq_exp E (-1)
  -- The term at the coset of `ι_w(ϖ ^ z)` is `r ^ |z|`.
  have hterm (z : ℤ) : vacuumCoeffNorm M (cosetRep
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace})) = r ^ z.natAbs := by
    have hu : ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)) ∈
        supportedOn E ι ({w, w.conjPlace} ∪ conjPlace ⁻¹' {w, w.conjPlace}) := by
      rw [preimage_conjPlace_pair, Set.union_self]
      exact ofSplitPlace_mem_supportedOn hw _
    have h := relIndexLattice_mul_right_of_mem (Subgroup.mem_inf.1 (inv_mul_cosetRep_mem hu)).1
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)))
    rw [mul_inv_cancel_left] at h
    rw [vacuumCoeffNorm_def, h, relIndexLattice_ofSplitPlace_scalar_zpow hw hϖ, Fintype.card_unique,
      one_mul, Nat.cast_pow]
    exact (Real.rpow_pow_comm (Nat.cast_nonneg _) _ _).symm
  rw [← (Equiv.ofBijective _
    (mk_ofSplitPlace_scalar_zpow_bijective (ι := ι) hw hϖ)).hasSum_iff]
  have hvalue : (1 - (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ))) / (1 - r) ^ 2 =
      ∑' z : ℤ, r ^ z.natAbs := by
    have : 1 - r ≠ 0 := (sub_pos.2 hr1).ne'
    rw [tsum_pow_natAbs hr0 hr1, hr2]
    field_simp
    ring
  rw [hvalue]
  convert (summable_pow_natAbs hr0 hr1).hasSum using 1
  exact funext hterm

end TauCeti.finiteAdelicUnitaryGroup
