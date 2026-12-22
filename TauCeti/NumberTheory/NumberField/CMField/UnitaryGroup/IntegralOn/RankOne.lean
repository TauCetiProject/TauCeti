/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Determinant
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# The cosets of the level at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. For a finite place `w` of `E` let `K_w` be the level at
`{w, conj w}` (`TauCeti.finiteAdelicUnitaryGroup.integralOn`). This file describes `G_f/K_w`.

The coset of `g` is determined by the valuation of `det g_w`. By unitarity the valuations of
`det g_w` and `det g_{conj w}` are inverse to each other. So if `conj w = w` there is one coset. If
`conj w ≠ w`, the cosets are represented by the elements `ι_w(ϖ ^ z)`, `z ∈ ℤ`, for a uniformizer
`ϖ` at `w` and the embedding `ι_w : GL_1(E_w) → G_f`
(`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.mk_eq_mk_iff_valued_det_proj_eq`: in rank one, two elements have
  the same coset exactly when their determinants at `w` have the same valuation.
* `TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top_of_conjPlace_eq`: if `conj w = w`,
  then `K_w = G_f` in rank one.
* `TauCeti.finiteAdelicUnitaryGroup.mk_ofSplitPlace_scalar_zpow_bijective`: if `conj w ≠ w`, then
  `z ↦ ι_w(ϖ ^ z) K_w` is a bijection `ℤ → G_f/K_w` in rank one.

## Attribution

Adapted from the description of the cosets in `New.exists_hasSum_vacuumCoeff_at_place` in
`src/Lib/SiegelWeil/RallisInner/SharpData.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Unique ι] {w : HeightOneSpectrum (𝓞 E)}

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
    rw [GeneralLinearGroup.det_scalar_of_unique, Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ,
      ← WithZero.exp_zsmul]
    simp
  refine ⟨fun a b h ↦ ?_, fun q ↦ ?_⟩
  · rw [mk_eq_mk_iff_valued_det_proj_eq, proj_ofSplitPlace_self, proj_ofSplitPlace_self,
      hdet, hdet] at h
    exact neg_injective (WithZero.exp_injective h)
  · induction q using QuotientGroup.induction_on with | H g => ?_
    refine ⟨-WithZero.log
      (Valued.v (GeneralLinearGroup.det (proj E ι w g) : w.adicCompletion E)), ?_⟩
    rw [mk_eq_mk_iff_valued_det_proj_eq, proj_ofSplitPlace_self, hdet, neg_neg,
      WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))]

end TauCeti.finiteAdelicUnitaryGroup
