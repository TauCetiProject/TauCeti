/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.LatticeIndex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The vacuum sum at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. For a finite place `w` of `E` let `K_w` be the level at
`{w, conj w}` (`TauCeti.finiteAdelicUnitaryGroup.integralOn`). This file describes `G_f/K_w` and
sums over it the moduli `[L : L ∩ g⁻¹L] ^ (-M/2)` of the vacuum coefficients
(`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm`), where `L = Ô`.

The coset of `g` is determined by the valuation of `det g_w`. By unitarity the valuations of
`det g_w` and `det g_{conj w}` are inverse to each other. So if `conj w = w` there is one coset. If
`conj w ≠ w`, the cosets are represented by the elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, for a uniformizer
`ϖ` at `w`, and the lattice index of `ι_w(ϖ ^ z)` is `q_w ^ |z|`
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_scalar_zpow`). The sum is then a
geometric series in both directions, with value `(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.mem_range_map_adicCompletionIntegers_iff_valued_det_eq_one`:
  a matrix of size one over `K_v` is invertible over `𝒪_v` exactly when its determinant has
  valuation `1`.
* `TauCeti.finiteAdelicUnitaryGroup.mk_eq_mk_iff_valued_det_proj_eq`: in rank one, two elements have
  the same coset exactly when their determinants at `w` have the same valuation.
* `TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top_of_conjPlace_eq`: if `conj w = w`,
  then `K_w = G_f` in rank one.
* `TauCeti.finiteAdelicUnitaryGroup.mk_ofSplitPlace_scalar_zpow_bijective`: if `conj w ≠ w`, then
  `z ↦ ι_w(ϖ ^ z) K_w` is a bijection `ℤ → G_f/K_w` in rank one.
* `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq` and
  `TauCeti.finiteAdelicUnitaryGroup.hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_ne`: the sums of
  the moduli over `G_f/K_w`.

## Attribution

Adapted from `New.mem_localIntGL_unit_iff`, `New.vacuumCoeff_ofSplitPlace_uniformizer_zpow` and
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

namespace IsDedekindDomain.HeightOneSpectrum

/-- A matrix `x ∈ GL_1(K_v)` lies in `GL_1(𝒪_v)` exactly when its determinant has valuation `1`. -/
theorem mem_range_map_adicCompletionIntegers_iff_valued_det_eq_one
    {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Fintype ι] [DecidableEq ι] [Unique ι] {v : HeightOneSpectrum R}
    {x : GL ι (v.adicCompletion K)} :
    x ∈ (GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range ↔
      Valued.v (GeneralLinearGroup.det x : v.adicCompletion K) = 1 := by
  rw [GeneralLinearGroup.mem_range_map_iff_det_mem_range]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨u, hu⟩
    rw [← hu, Units.coe_map]
    simpa using adicCompletionIntegers.isUnit_iff_valued_eq_one.1 u.isUnit
  · obtain ⟨u, hu⟩ := (adicCompletionIntegers.isUnit_iff_valued_eq_one
      (a := ⟨GeneralLinearGroup.det x, (mem_adicCompletionIntegers _ _ _).2 h.le⟩)).2
      (by rwa [Subtype.coe_mk])
    exact ⟨u, Units.ext (by rw [Units.coe_map, hu]; simp)⟩

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {w : HeightOneSpectrum (𝓞 E)}

/-! ### The cosets in rank one -/

section RankOne

variable [Unique ι]

/-- **The coset of `g` in rank one** is determined by the valuation of `det g_w`. -/
theorem mk_eq_mk_iff_valued_det_proj_eq {g h : finiteAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) = h ↔
      Valued.v (GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E) =
        Valued.v (GeneralLinearGroup.det (proj E ι w h) : w.adicCompletion E) := by
  have h0 (x : GL ι (w.adicCompletion E)) :
      Valued.v (GeneralLinearGroup.det x : w.adicCompletion E) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (Units.ne_zero _)
  rw [QuotientGroup.eq, integralOn_pair_eq_comap_proj, Subgroup.mem_comap,
    mem_range_map_adicCompletionIntegers_iff_valued_det_eq_one]
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀]
  exact inv_mul_eq_one₀ (h0 _)

/-- **One coset at a place fixed by conjugation.** In rank one, if `conj w = w`, then every element
of `G_f` is integral at `w`. -/
theorem integralOn_pair_eq_top_of_conjPlace_eq (hw : w.conjPlace = w) :
    integralOn E ι {w, w.conjPlace} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  have h := valued_det_proj_conjPlace_mul_valued_det_proj_eq_one w g
  rw [hw, ← sq] at h
  -- The valuation of `det g_w` is `1`, so `g` has the coset of `1`.
  have h1 : ((1 : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) = g := by
    rw [mk_eq_mk_iff_valued_det_proj_eq, map_one, map_one, Units.val_one, map_one,
      (pow_eq_one_iff.1 h).resolve_right two_ne_zero]
  simpa using QuotientGroup.eq.1 h1

/-- **The cosets at a split place in rank one.** Let `conj w ≠ w` and let `ϖ` be a uniformizer at
`w`. The elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, represent each coset of the level at `{w, conj w}` once. -/
theorem mk_ofSplitPlace_scalar_zpow_bijective (hw : w.conjPlace ≠ w) {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) :
    Function.Bijective fun z : ℤ ↦ (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) := by
  have hdet (z : ℤ) : Valued.v (GeneralLinearGroup.det (GeneralLinearGroup.scalar ι (ϖ ^ z)) :
      w.adicCompletion E) = WithZero.exp (-z) := by
    rw [GeneralLinearGroup.valuation_det_scalar_zpow hϖ, Fintype.card_unique, Nat.cast_one, one_mul]
  refine ⟨fun a b h ↦ ?_, fun q ↦ ?_⟩
  · rw [mk_eq_mk_iff_valued_det_proj_eq, proj_ofSplitPlace_self, proj_ofSplitPlace_self,
      hdet, hdet] at h
    exact neg_injective (WithZero.exp_injective h)
  · induction q using QuotientGroup.induction_on with | H g => ?_
    refine ⟨-WithZero.log
      (Valued.v (GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E)), ?_⟩
    rw [mk_eq_mk_iff_valued_det_proj_eq, proj_ofSplitPlace_self, hdet, neg_neg,
      WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))]

/-! ### The sum of the moduli -/

/-- **The sum of the moduli at a place fixed by conjugation.** In rank one, if `conj w = w`, the
moduli of the vacuum coefficients have sum `1` over the cosets of the level at `{w, conj w}`: there
is one coset. -/
theorem hasSum_vacuumCoeffNorm_cosetRep_of_conjPlace_eq (hw : w.conjPlace = w) (M : ℕ) :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      vacuumCoeffNorm M (cosetRep q)) 1 := by
  have hq (q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) :
      q = ((1 : finiteAdelicUnitaryGroup E ι) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    rw [QuotientGroup.eq, integralOn_pair_eq_top_of_conjPlace_eq hw]
    exact Subgroup.mem_top _
  have h1 := vacuumCoeffNorm_eq_one_of_mem_integralAdelicUnitaryGroup
    ((cosetRep_mem_integralAdelicUnitaryGroup_iff (E := E) (ι := ι) (A := {w, w.conjPlace}) _).2
      rfl) M
  exact h1 ▸ hasSum_single _ fun q h ↦ absurd (hq q) h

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

end RankOne

end TauCeti.finiteAdelicUnitaryGroup
