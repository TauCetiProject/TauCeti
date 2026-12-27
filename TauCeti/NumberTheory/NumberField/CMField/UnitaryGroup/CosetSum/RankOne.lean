/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CosetSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn.RankOne

/-!
# Coset sums at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. Let `K₀ ⊆ G_f` be the integral subgroup
(`TauCeti.integralAdelicUnitaryGroup`) and, for a set `S` of finite places of `E`, let `G_f^S` be
the group of the elements supported on `S` (`TauCeti.finiteAdelicUnitaryGroup.supportedOn`). For a
finite place `w` with `conj w ≠ w`, let `ι_w : GL₁(E_w) → G_f` be the embedding at `w`
(`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`); for `x ∈ E_wˣ`, `ι_w(x)` is its value at the
scalar matrix `x`.

For a finite place `w` of `E`, this file evaluates `cosetSum f {w, conj w}` for functions `f` on
`G_f`. These are the local factors at the pairs `{w, conj w}` that the factorization over the places
`TauCeti.finiteAdelicUnitaryGroup.cosetSum_eq_of_hasProd` takes as input. The motivating `f` is the
vacuum coefficient of the inner product formula of Rallis.

* If `conj w = w`, the level at `{w, conj w}` is all of `G_f`
  (`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top_of_conjPlace_eq`), so there is one
  coset, and the sum is `f 1` if `f` agrees with `f 1` on `K₀ ∩ G_f^{{w}}`.
* If `conj w ≠ w` and `ϖ` is a uniformiser at `w`, the cosets are indexed by `ℤ` via
  `z ↦ ι_w(ϖ ^ z)` (`TauCeti.finiteAdelicUnitaryGroup.mk_ofSplitPlace_scalar_zpow_bijective`). Let
  `f` be right invariant under `K₀ ∩ G_f^{{w, conj w}}` on `G_f^{{w, conj w}}`, with
  `f(ι_w(ϖ ^ n)) = a ^ n` for `n ≥ 0` and `f(ι_w(ϖ ^ (-n))) = b ^ n` for `n ≥ 1`, where
  `‖a‖, ‖b‖ < 1`. The sum is then a geometric series in both directions, with value
  `(1 - a * b) / ((1 - a) * (1 - b))`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.hasSum_comp_cosetRep_of_conjPlace_eq` and
  `TauCeti.finiteAdelicUnitaryGroup.cosetSum_pair_of_conjPlace_eq`: the sum at a place fixed by
  conjugation.
* `TauCeti.finiteAdelicUnitaryGroup.hasSum_comp_cosetRep_of_conjPlace_ne` and
  `TauCeti.finiteAdelicUnitaryGroup.cosetSum_pair_of_conjPlace_ne`: the sum at a split place for
  geometric coefficients.

## Attribution

Adapted from `New.vacuumSum_pair` in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here from the vacuum
coefficient to functions `f` with the invariance stated above and, at a split place, the stated
geometric values.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Unique ι] {w : HeightOneSpectrum (𝓞 E)}

section Fixed

variable {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
  {f : finiteAdelicUnitaryGroup E ι → X} (hw : w.conjPlace = w)
  (hf : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w}, f k = f 1)
include hw hf

/-- **Rank-one coset sum at a place fixed by conjugation.** In rank one (`Unique ι`), if
`conj w = w` and `f` agrees with `f 1` on `K₀ ∩ G_f^{{w}}`, then `cosetSum f {w, conj w} = f 1`. -/
theorem cosetSum_pair_of_conjPlace_eq : cosetSum f {w, w.conjPlace} = f 1 := by
  rw [cosetSum_eq_of_integralOn_eq_top f (integralOn_pair_eq_top_of_conjPlace_eq hw)]
  refine hf _ (Subgroup.mem_inf.2 ⟨(cosetRep_mem_integralAdelicUnitaryGroup_iff _).2 rfl, ?_⟩)
  refine supportedOn_mono ?_ (cosetRep_mem_supportedOn _)
  rw [preimage_conjPlace_pair, Set.union_self, hw, Set.pair_eq_singleton]

/-- **Rank-one sum over the cosets at a place fixed by conjugation.** Under the hypotheses of
`cosetSum_pair_of_conjPlace_eq`, the values of `f` at the representatives of the cosets of the level
at `{w, conj w}` have sum `f 1`. -/
theorem hasSum_comp_cosetRep_of_conjPlace_eq :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      f (cosetRep q)) (f 1) := by
  have := QuotientGroup.subsingleton_iff.2 (integralOn_pair_eq_top_of_conjPlace_eq (ι := ι) hw)
  rw [← cosetSum_pair_of_conjPlace_eq hw hf, cosetSum_def]
  exact Summable.of_finite.hasSum

end Fixed

section Split

variable {𝕜 : Type*} [NormedField 𝕜] {f : finiteAdelicUnitaryGroup E ι → 𝕜}
  (hw : w.conjPlace ≠ w) {ϖ : (w.adicCompletion E)ˣ}
  (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1))
  (hf : ∀ u ∈ supportedOn E ι {w, w.conjPlace},
    ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace}, f (u * k) = f u)
  {a b : 𝕜} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
  (hf_pos : ∀ n : ℕ,
    f (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ)))) = a ^ n)
  (hf_neg : ∀ n : ℕ,
    f (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ (-(n + 1 : ℤ))))) = b ^ (n + 1))
include hϖ hf ha hb hf_pos hf_neg

/-- **Rank-one sum over the cosets at a split place.** In rank one (`Unique ι`), let `w` be a split
place (`conj w ≠ w`) and `ϖ` a uniformiser at `w`. If `f` is right invariant under
`K₀ ∩ G_f^{{w, conj w}}` on `G_f^{{w, conj w}}`, `f (ι_w(ϖ ^ n)) = a ^ n` for all `n : ℕ`, and
`f (ι_w(ϖ ^ (-(n + 1)))) = b ^ (n + 1)` for all `n : ℕ` with `‖a‖ < 1` and `‖b‖ < 1`, then the
values of `f` at the representatives of the cosets of the level at `{w, conj w}` have sum
`(1 - a * b) / ((1 - a) * (1 - b))`. -/
theorem hasSum_comp_cosetRep_of_conjPlace_ne :
    HasSum (fun q : finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace} ↦
      f (cosetRep q)) ((1 - a * b) / ((1 - a) * (1 - b))) := by
  have hterm (z : ℤ) : f (cosetRep
      (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)) :
        finiteAdelicUnitaryGroup E ι ⧸ integralOn E ι {w, w.conjPlace})) =
      f (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z))) := by
    apply apply_cosetRep_mk <;> rw [preimage_conjPlace_pair, Set.union_self]
    exacts [hf, ofSplitPlace_mem_supportedOn hw _]
  have ha1 : 1 - a ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at ha)
  have hb1 : 1 - b ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hb)
  have hvalue : (1 - a * b) / ((1 - a) * (1 - b)) = (1 - a)⁻¹ + b * (1 - b)⁻¹ := by
    field_simp
    ring
  rw [← (Equiv.ofBijective _ (mk_ofSplitPlace_scalar_zpow_bijective hw hϖ)).hasSum_iff, hvalue]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · simpa only [Function.comp_apply, Equiv.ofBijective_apply, hterm, hf_pos] using
      hasSum_geometric_of_norm_lt_one ha
  · simpa only [Function.comp_apply, Equiv.ofBijective_apply, hterm, hf_neg, pow_succ'] using
      (hasSum_geometric_of_norm_lt_one hb).mul_left b

/-- **Rank-one coset sum at a split place.** Under the hypotheses of
`hasSum_comp_cosetRep_of_conjPlace_ne`,
`cosetSum f {w, conj w} = (1 - a * b) / ((1 - a) * (1 - b))`. -/
theorem cosetSum_pair_of_conjPlace_ne :
    cosetSum f {w, w.conjPlace} = (1 - a * b) / ((1 - a) * (1 - b)) := by
  rw [cosetSum_def]
  exact (hasSum_comp_cosetRep_of_conjPlace_ne hw hϖ hf ha hb hf_pos hf_neg).tsum_eq

end Split

end TauCeti.finiteAdelicUnitaryGroup
