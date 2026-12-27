/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CosetSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn.RankOne

/-!
# Coset sums at one place in rank one

Let `E` be a CM field and `G_f = U(1)(𝔸_f)` the finite adelic unitary group in rank one, written
with an index type `ι` with one element. For a finite place `w` of `E`, this file evaluates
`cosetSum f {w, conj w}` for a function `f` on `G_f`.

If `conj w = w`, the level at `{w, conj w}` is all of `G_f`
(`TauCeti.finiteAdelicUnitaryGroup.integralOn_pair_eq_top_of_conjPlace_eq`), so there is a single
coset and `cosetSum f {w, conj w} = f 1` whenever `f` agrees with `f 1` on `K₀ ∩ G_f^{{w}}`
(`TauCeti.finiteAdelicUnitaryGroup.cosetSum_pair_of_conjPlace_eq`). If `conj w ≠ w` and `ϖ` is a
uniformiser at `w`, the cosets are indexed by `ℤ` via `z ↦ ι_w(ϖ ^ z)`
(`TauCeti.finiteAdelicUnitaryGroup.mk_ofSplitPlace_scalar_zpow_bijective`); when `f` is right
invariant under `K₀ ∩ G_f^{{w, conj w}}` on `G_f^{{w, conj w}}` and acts geometrically on the
positive and negative powers of `ι_w(ϖ)` with ratios `a` and `b` of norm `< 1`, the sum is
`(1 - a * b) / ((1 - a) * (1 - b))`
(`TauCeti.finiteAdelicUnitaryGroup.cosetSum_pair_of_conjPlace_ne`).

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.cosetSum_pair_of_conjPlace_eq`: rank-one coset sum at a place
  fixed by conjugation.
* `TauCeti.finiteAdelicUnitaryGroup.cosetSum_pair_of_conjPlace_ne`: rank-one coset sum at a split
  place for geometric coefficients.

## Attribution

Adapted from `New.vacuumSum_pair` in `src/Lib/SiegelWeil/RallisInner/SharpData.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized here to arbitrary coefficient functions `f`
on `G_f`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Unique ι] {w : HeightOneSpectrum (𝓞 E)}

/-- **Rank-one coset sum at a place fixed by conjugation.** In rank one (`Unique ι`), if
`conj w = w` and `f` agrees with `f 1` on `K₀ ∩ G_f^{{w}}`, then `cosetSum f {w, conj w} = f 1`. -/
theorem cosetSum_pair_of_conjPlace_eq {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {f : finiteAdelicUnitaryGroup E ι → X} (hw : w.conjPlace = w)
    (hf : ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w}, f k = f 1) :
    cosetSum f {w, w.conjPlace} = f 1 := by
  rw [cosetSum_eq_of_integralOn_eq_top f (integralOn_pair_eq_top_of_conjPlace_eq (E := E) hw)]
  refine hf _ (Subgroup.mem_inf.2 ⟨(cosetRep_mem_integralAdelicUnitaryGroup_iff _).2 rfl, ?_⟩)
  refine supportedOn_mono ?_ (cosetRep_mem_supportedOn _)
  rw [preimage_conjPlace_pair, Set.union_self, hw, Set.pair_eq_singleton]

/-- **Rank-one coset sum at a split place.** In rank one (`Unique ι`), let `w` be a split place
(`conj w ≠ w`) and `ϖ` a uniformiser at `w`. If `f` is right invariant under
`K₀ ∩ G_f^{{w, conj w}}` on `G_f^{{w, conj w}}`, `f (ι_w(ϖ ^ n)) = a ^ n` for all `n : ℕ`, and
`f (ι_w(ϖ ^ (-(n + 1)))) = b ^ (n + 1)` for all `n : ℕ` with `‖a‖ < 1` and `‖b‖ < 1`, then
`cosetSum f {w, conj w} = (1 - a * b) / ((1 - a) * (1 - b))`. -/
theorem cosetSum_pair_of_conjPlace_ne {𝕜 : Type*} [NormedField 𝕜]
    {f : finiteAdelicUnitaryGroup E ι → 𝕜} (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1))
    (hf : ∀ u ∈ supportedOn E ι {w, w.conjPlace},
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓ supportedOn E ι {w, w.conjPlace}, f (u * k) = f u)
    {a b : 𝕜} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hf_pos : ∀ n : ℕ,
      f (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ)))) = a ^ n)
    (hf_neg : ∀ n : ℕ,
      f (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ (-(n + 1 : ℤ))))) =
        b ^ (n + 1)) :
    cosetSum f {w, w.conjPlace} = (1 - a * b) / ((1 - a) * (1 - b)) := by
  have hf' : ∀ u ∈ supportedOn E ι ({w, w.conjPlace} ∪ conjPlace ⁻¹' {w, w.conjPlace}),
      ∀ k ∈ integralAdelicUnitaryGroup E ι ⊓
        supportedOn E ι ({w, w.conjPlace} ∪ conjPlace ⁻¹' {w, w.conjPlace}),
      f (u * k) = f u := by
    simpa only [preimage_conjPlace_pair, Set.union_self] using hf
  have hr (z : ℤ) : ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z)) ∈
      supportedOn E ι ({w, w.conjPlace} ∪ conjPlace ⁻¹' {w, w.conjPlace}) := by
    rw [preimage_conjPlace_pair, Set.union_self]
    exact ofSplitPlace_mem_supportedOn hw _
  have ha1 : 1 - a ≠ 0 := sub_ne_zero.2 fun h ↦ by linarith [h ▸ norm_one (α := 𝕜) ▸ ha]
  have hb1 : 1 - b ≠ 0 := sub_ne_zero.2 fun h ↦ by linarith [h ▸ norm_one (α := 𝕜) ▸ hb]
  rw [cosetSum_eq_tsum hf' hr (mk_ofSplitPlace_scalar_zpow_bijective hw hϖ),
    tsum_of_nat_of_neg_add_one
      ((summable_geometric_of_norm_lt_one ha).congr fun n ↦ (hf_pos n).symm)
      (((summable_geometric_of_norm_lt_one hb).mul_left b).congr fun n ↦ by
        rw [← pow_succ', hf_neg])]
  simp_rw [hf_pos, hf_neg, pow_succ', tsum_mul_left, tsum_geometric_of_norm_lt_one ha,
    tsum_geometric_of_norm_lt_one hb]
  field_simp [ha1, hb1]
  ring

end TauCeti.finiteAdelicUnitaryGroup
