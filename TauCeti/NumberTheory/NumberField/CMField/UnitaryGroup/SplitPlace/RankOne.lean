/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.LatticeIndex
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Modulus
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The cosets at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. For a finite place `w` of `E` let `K_w` be the level at
`{w, conj w}` (`TauCeti.finiteAdelicUnitaryGroup.integralOn`). This file describes `G_f/K_w` and
sums over it the moduli `[L : L ∩ g⁻¹L] ^ (-M/2)` of the vacuum coefficients
(`TauCeti.finiteAdelicUnitaryGroup.vacuumCoeffNorm`), where `L = Ô`.

The coset of `g` is determined by the valuation of `det g_w`. By unitarity the valuations of
`det g_w` and `det g_{conj w}` are inverse to each other. So if `conj w = w` there is one coset. If
`conj w ≠ w`, the cosets are represented by the elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, for a uniformizer
`ϖ` at `w`, and the lattice index of `ι_w(ϖ ^ z)` is `q_w ^ |z|`. The sum is then a geometric series
in both directions, with value `(1 - q_w ^ (-M)) / (1 - q_w ^ (-M/2)) ^ 2`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.valued_det_proj_conjPlace_mul`: in any rank,
  `|det g_{conj w}| |det g_w| = 1`.
* `TauCeti.finiteAdelicUnitaryGroup.mk_eq_mk_iff_valued_det_proj_eq`: in rank one, two elements have
  the same coset exactly when their determinants at `w` have the same valuation.
* `TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top`: if `conj w = w`, then `K_w = G_f` in
  rank one.
* `TauCeti.finiteAdelicUnitaryGroup.bijective_mk_ofSplitPlace_scalar_zpow`: if `conj w ≠ w`, then
  `z ↦ ι_w(ϖ ^ z) K_w` is a bijection `ℤ → G_f/K_w` in rank one.
* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_scalar_zpow`: the lattice index of
  `ι_w(ϖ ^ z)` is `q_w ^ |z|`.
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

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {w : HeightOneSpectrum (𝓞 E)}

/-- **Unitarity and valuations.** For `g ∈ G_f`, the valuations of the determinants of the
components at `conj w` and at `w` are inverse to each other. -/
theorem valued_det_proj_conjPlace_mul (w : HeightOneSpectrum (𝓞 E))
    (g : finiteAdelicUnitaryGroup E ι) :
    Valued.v (GeneralLinearGroup.det (proj E ι w.conjPlace g) : w.conjPlace.adicCompletion E) *
      Valued.v (GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E) = 1 := by
  have hdet (v : HeightOneSpectrum (𝓞 E)) :
      (GeneralLinearGroup.det (proj E ι v g) : v.adicCompletion E) =
        (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) v := by
    rw [proj_eq_map, GeneralLinearGroup.map_det]
    exact FiniteAdeleRing.proj_apply v _
  have h : star (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) *
      (GeneralLinearGroup.det (g : GL ι 𝔸ᶠ[E]) : 𝔸ᶠ[E]) = 1 := by
    rw [GeneralLinearGroup.val_det_apply]
    exact Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property))
  rw [hdet, hdet, ← FiniteAdeleRing.valued_star_apply, ← map_mul, ← FiniteAdeleRing.mul_apply, h,
    FiniteAdeleRing.one_apply, map_one]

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
  -- A matrix of size one is its determinant, so it is invertible over `𝒪_w` exactly when its
  -- determinant is a unit.
  have hentry (x : GL ι (w.adicCompletion E)) :
      (x : Matrix ι ι (w.adicCompletion E)) default default = GeneralLinearGroup.det x := by
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_unique]
  have hmem (x : GL ι (w.adicCompletion E)) :
      x ∈ (GeneralLinearGroup.map (n := ι) (w.adicCompletionIntegers E).subtype).range ↔
        Valued.v (GeneralLinearGroup.det x : w.adicCompletion E) = 1 := by
    refine (GeneralLinearGroup.mem_range_map_subtype_iff
      (w.adicCompletionIntegers E).toSubring).trans ?_
    simp only [Unique.forall_iff, ValuationSubring.mem_toSubring, mem_adicCompletionIntegers,
      hentry, map_inv, Units.val_inv_eq_inv_val, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 (h0 x))]
    exact le_antisymm_iff.symm
  rw [QuotientGroup.eq, integralOn_pair_eq_comap_proj, Subgroup.mem_comap, hmem]
  simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_inv₀]
  exact inv_mul_eq_one₀ (h0 _)

/-- **One coset at a place fixed by conjugation.** In rank one, if `conj w = w`, then every element
of `G_f` is integral at `w`. -/
theorem integralOn_pair_eq_top (hw : w.conjPlace = w) : integralOn E ι {w, w.conjPlace} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  have h := valued_det_proj_conjPlace_mul w g
  rw [hw, ← sq] at h
  -- The valuation of `det g_w` is `1`, so `g` has the coset of `1`.
  have h1 : ((1 : finiteAdelicUnitaryGroup E ι) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) = g := by
    rw [mk_eq_mk_iff_valued_det_proj_eq, map_one, map_one, Units.val_one, map_one,
      (pow_eq_one_iff.1 h).resolve_right two_ne_zero]
  simpa using QuotientGroup.eq.1 h1

omit [IsCMField E] in
/-- The determinant of the scalar `ϖ ^ z` in rank one has order `z`. -/
private theorem valued_det_scalar_zpow {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) (z : ℤ) :
    Valued.v (GeneralLinearGroup.det (GeneralLinearGroup.scalar ι (ϖ ^ z)) : w.adicCompletion E) =
      WithZero.exp (-z) := by
  rw [GeneralLinearGroup.det_scalar, Fintype.card_unique, pow_one, Units.val_zpow_eq_zpow_val,
    map_zpow₀, hϖ, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one]

/-- **The cosets at a split place in rank one.** Let `conj w ≠ w` and let `ϖ` be a uniformizer at
`w`. The elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, represent each coset of the level at `{w, conj w}` once. -/
theorem bijective_mk_ofSplitPlace_scalar_zpow (hw : w.conjPlace ≠ w) {ϖ : (w.adicCompletion E)ˣ}
    (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1)) :
    Function.Bijective fun z : ℤ ↦ (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)) :
      finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace}) := by
  refine ⟨fun a b h ↦ ?_, fun q ↦ ?_⟩
  · rw [mk_eq_mk_iff_valued_det_proj_eq, proj_ofSplitPlace_self, proj_ofSplitPlace_self,
      valued_det_scalar_zpow hϖ, valued_det_scalar_zpow hϖ] at h
    exact neg_injective (WithZero.exp_injective h)
  · induction q using QuotientGroup.induction_on with | H g => ?_
    refine ⟨-WithZero.log
      (Valued.v (GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E)), ?_⟩
    rw [mk_eq_mk_iff_valued_det_proj_eq, proj_ofSplitPlace_self, valued_det_scalar_zpow hϖ, neg_neg,
      WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))]

/-- **The lattice index of `ι_w(ϖ ^ z)` in rank one**, for a uniformizer `ϖ` at a place `w` with
`conj w ≠ w`, is `q_w ^ |z|`. -/
theorem relIndexLattice_ofSplitPlace_scalar_zpow (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1))
    (z : ℤ) :
    relIndexLattice (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z))) =
      w.asIdeal.absNorm ^ z.natAbs := by
  have hentry (x : GL ι (w.adicCompletion E)) :
      (x : Matrix ι ι (w.adicCompletion E)) default default = GeneralLinearGroup.det x := by
    rw [GeneralLinearGroup.val_det_apply, Matrix.det_unique]
  have hint (n : ℕ) (i j : ι) :
      (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ)) : Matrix ι ι (w.adicCompletion E)) i j ∈
        w.adicCompletionIntegers E := by
    rw [Unique.eq_default i, Unique.eq_default j, hentry, mem_adicCompletionIntegers,
      valued_det_scalar_zpow hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact neg_nonpos.2 n.cast_nonneg
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.natAbs_natCast]
    exact relIndexLattice_ofSplitPlace hw (hint n) (valued_det_scalar_zpow hϖ n)
  · rw [_root_.zpow_neg, map_inv, map_inv, Int.natAbs_neg, Int.natAbs_natCast]
    exact relIndexLattice_ofSplitPlace_inv hw (hint n) (valued_det_scalar_zpow hϖ n)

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
    rw [QuotientGroup.eq, integralOn_pair_eq_top hw]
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
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer E
  have hϖ : Valued.v (π : w.adicCompletion E) = WithZero.exp (-1) := by
    rw [valuedAdicCompletion_eq_valuation', hπ]
  have hπ0 : (π : w.adicCompletion E) ≠ 0 :=
    (Valuation.ne_zero_iff Valued.v).1 (hϖ ▸ WithZero.exp_ne_zero)
  -- The term at the coset of `ι_w(ϖ ^ z)` is `r ^ |z|`.
  have hterm (z : ℤ) : vacuumCoeffNorm M (cosetRep
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (Units.mk0 _ hπ0 ^ z)) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace})) = r ^ z.natAbs := by
    have hu : ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (Units.mk0 _ hπ0 ^ z)) ∈
        supportedOn E ι ({w, w.conjPlace} ∪ conjPlace ⁻¹' {w, w.conjPlace}) := by
      rw [preimage_conjPlace_pair, Set.union_self]
      exact ofSplitPlace_mem_supportedOn hw _
    have h := vacuumCoeffNorm_mul_mul_of_mem_integralAdelicUnitaryGroup (one_mem _)
      (Subgroup.mem_inf.1 (inv_mul_cosetRep_mem hu)).1 M
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (Units.mk0 _ hπ0 ^ z)))
    rw [one_mul, mul_inv_cancel_left] at h
    rw [h, vacuumCoeffNorm_def, relIndexLattice_ofSplitPlace_scalar_zpow hw hϖ, Nat.cast_pow]
    exact (Real.rpow_pow_comm (Nat.cast_nonneg _) _ _).symm
  rw [← (Equiv.ofBijective _
    (bijective_mk_ofSplitPlace_scalar_zpow (ι := ι) hw (ϖ := Units.mk0 _ hπ0) hϖ)).hasSum_iff]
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
