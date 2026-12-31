/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CosetSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.LatticeIndex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Coefficient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CosetSum.RankOne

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
geometric series in both directions. For positive `M`, the moduli sum to
`(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2`.

At a split place and for positive `M`, if `b ∘ det` is trivial on the integral subgroup supported
on `{w, conj w}`, the complex vacuum coefficients also have a geometric series in each direction.
For `g = ι_w(ϖ)`, their ratios are `mc(g)` and `mc(g⁻¹)`, whose product is `q_w ^ (-M)`. The complex
sum is `(1 - q_w ^ (-M)) / ((1 - mc(g)) * (1 - mc(g⁻¹)))`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq` and
  `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_ne`: the sums of
  the moduli over `G_f/K_w`.
* `TauCeti.WeilData.hasSum_vacuumCoeff_cosetRep_of_conjPlace_eq` and
  `TauCeti.WeilData.cosetSum_vacuumCoeff_pair_of_conjPlace_eq`: the complex vacuum sum is `1` at a
  place fixed by conjugation when the determinant character is trivial on the supported integral
  subgroup.
* `TauCeti.WeilData.hasSum_vacuumCoeff_cosetRep_of_conjPlace_ne`: the complex vacuum sum for
  positive `M` at a split place when the determinant character is trivial on the supported
  integral subgroup.

## Attribution

Adapted from `New.vacuumCoeff_ofSplitPlace_uniformizer_zpow` and
`New.exists_hasSum_vacuumCoeff_at_place` in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
The split-place sum follows the computation of the character-weighted coefficients in that source,
and the modulus sum uses the corresponding absolute values.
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
  have h1 {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ integralAdelicUnitaryGroup E ι) :
      vacuumCoeffNorm M k = 1 :=
    vacuumCoeffNorm_eq_one_of_mem_integralAdelicUnitaryGroup hk M
  simpa only [h1 (one_mem _)] using hasSum_comp_cosetRep_of_conjPlace_eq
    (f := vacuumCoeffNorm M) hw fun k hk ↦ (h1 hk.1).trans (h1 (one_mem _)).symm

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
  -- The value at `ι_w(ϖ ^ z)` is `r ^ |z|`.
  have hterm (z : ℤ) : vacuumCoeffNorm M
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z))) = r ^ z.natAbs := by
    rw [vacuumCoeffNorm_def, relIndexLattice_ofSplitPlace_scalar_zpow hw hϖ, Fintype.card_unique,
      one_mul, Nat.cast_pow]
    exact (Real.rpow_pow_comm (Nat.cast_nonneg _) _ _).symm
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  rw [hr2, sq, sq]
  exact hasSum_comp_cosetRep_of_conjPlace_ne hw hϖ
    (fun u _ k hk ↦ vacuumCoeffNorm_mul_right_of_mem hk.1 M u) hr hr
    (fun n ↦ by rw [hterm, Int.natAbs_natCast])
    (fun n ↦ by rw [hterm, show (-(n + 1 : ℤ)).natAbs = n + 1 by lia])

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.WeilData

open finiteAdelicUnitaryGroup
open TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}
  (W : WeilData Φ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : HeightOneSpectrum (𝓞 E)}

/-- **The complex vacuum sum at a place fixed by conjugation.** In rank one, if `conj w = w` and
the automorphic character `b` is trivial after determinant on the integral elements supported on
`{w, conj w}`, then the complex vacuum coefficients sum to `1` over the cosets of the level at
`{w, conj w}`: there is one coset, and its representative is integral. -/
theorem hasSum_vacuumCoeff_cosetRep_of_conjPlace_eq [Unique ι] (hw : w.conjPlace = w) (M : ℕ)
    (b : normOneAutomorphicCharacters E)
    (hb : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace},
      b.val (detNormOneIdele E k) = 1) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      W.vacuumCoeff M b (cosetRep q)) 1 := by
  have hf : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w},
      W.vacuumCoeff (n := ι) M b k =
        W.vacuumCoeff (n := ι) M b (1 : finiteAdelicUnitaryGroup E ι) := by
    intro k hk
    have hk' : k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace} := by
      rwa [hw, Set.pair_eq_singleton]
    rw [W.vacuumCoeff_eq_inv_of_mem_integralAdelicUnitaryGroup (n := ι) M b
        (Subgroup.mem_inf.1 hk).1,
      hb k hk', W.vacuumCoeff_one (n := ι)]
    simp
  have h := hasSum_comp_cosetRep_of_conjPlace_eq (f := W.vacuumCoeff M b) hw hf
  rwa [W.vacuumCoeff_one (n := ι)] at h

/-- **The complex vacuum sum at a place fixed by conjugation, as a coset sum.** Under the
hypotheses of `hasSum_vacuumCoeff_cosetRep_of_conjPlace_eq`,
`cosetSum (mc_{M,b}) {w, conj w} = 1`. -/
theorem cosetSum_vacuumCoeff_pair_of_conjPlace_eq [Unique ι] (hw : w.conjPlace = w) (M : ℕ)
    (b : normOneAutomorphicCharacters E)
    (hb : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace},
      b.val (detNormOneIdele E k) = 1) :
    cosetSum (ι := ι) (W.vacuumCoeff (n := ι) M b) {w, w.conjPlace} = 1 :=
  ((W.hasSum_vacuumCoeff_cosetRep_of_conjPlace_eq hw M b hb).tsum_eq.symm.trans
    (cosetSum_def (ι := ι) (W.vacuumCoeff (n := ι) M b) {w, w.conjPlace}).symm).symm

/-- At a split finite place `w` in rank one, let `ϖ` be a uniformizer, `g` its image in the
finite adelic unitary group, and `M` a positive natural exponent. If the automorphic character
`b` is trivial after determinant on integral elements supported on `{w, conj w}`, then its complex
vacuum coefficients sum over the local level cosets to `(1 - q_w ^ (-M)) / ((1 - mc(g)) *
(1 - mc(g⁻¹)))`, where `q_w` is the residue field cardinality. -/
theorem hasSum_vacuumCoeff_cosetRep_of_conjPlace_ne [Unique ι] (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1))
    {M : ℕ} (hM : 0 < M) (b : normOneAutomorphicCharacters E)
    (hb : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace},
      b.val (detNormOneIdele E k) = 1) :
    let g := ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι ϖ)
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      W.vacuumCoeff M b (cosetRep q))
      ((1 - (w.asIdeal.absNorm : ℂ)⁻¹ ^ M) /
        ((1 - W.vacuumCoeff M b g) * (1 - W.vacuumCoeff M b g⁻¹))) := by
  dsimp only
  set g := ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι ϖ)
  have hint : ∀ i j,
      (GeneralLinearGroup.scalar ι ϖ : Matrix ι ι (w.adicCompletion E)) i j ∈
        w.adicCompletionIntegers E := by
    refine GeneralLinearGroup.coe_scalar_apply_mem ((mem_adicCompletionIntegers _ _ _).mpr ?_)
    exact hϖ.le.trans (WithZero.exp_le_one_iff.mpr (by decide))
  have hΔ (k : ℕ) : W.finMultiplier ((g : GL ι 𝔸ᶠ[E]) ^ k) =
      W.finMultiplier (g : GL ι 𝔸ᶠ[E]) ^ k :=
    W.finMultiplier_pow_ofSplitPlace hw hint k
  have hidx : relIndexLattice g = w.asIdeal.absNorm := by
    simpa [g] using relIndexLattice_ofSplitPlace_scalar_zpow (ι := ι) hw hϖ 1
  have hq : (1 : ℝ) < w.asIdeal.absNorm := mod_cast Ideal.one_lt_absNorm w.ne_bot w.isPrime.ne_top
  have hsmall : (w.asIdeal.absNorm : ℝ) ^ (-(M : ℝ) / 2) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq
      (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.2 hM)) (by norm_num))
  rw [← hidx, ← W.vacuumCoeff_mul_vacuumCoeff_inv M b g]
  refine hasSum_comp_cosetRep_of_conjPlace_ne hw hϖ ?_ ?_ ?_ ?_ ?_
  · intro u _ k hk
    rw [W.vacuumCoeff_mul_right_eq_mul_inv_det_of_mem M b u hk.1, hb k hk, Units.val_one,
      inv_one, mul_one]
  · rwa [W.norm_vacuumCoeff, vacuumCoeffNorm_def, hidx]
  · rwa [W.vacuumCoeff_inv, Complex.norm_conj, W.norm_vacuumCoeff, vacuumCoeffNorm_def, hidx]
  · intro k
    simpa only [g, zpow_natCast, map_pow] using W.vacuumCoeff_pow M b g k (hΔ k)
  · intro k
    have hpow : W.vacuumCoeff M b (g ^ (k + 1))⁻¹ = W.vacuumCoeff M b g⁻¹ ^ (k + 1) := by
      rw [W.vacuumCoeff_inv, W.vacuumCoeff_pow M b g _ (hΔ _), map_pow, W.vacuumCoeff_inv]
    simpa only [g, _root_.zpow_neg, ← Nat.cast_succ, zpow_natCast, map_pow, map_inv] using hpow

end TauCeti.WeilData
