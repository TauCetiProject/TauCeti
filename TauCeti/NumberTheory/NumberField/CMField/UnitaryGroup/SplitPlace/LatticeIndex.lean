/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.NumberTheory.NumberField.Global.Adeles.Multiplier
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# The lattice index of an element at a split place

Let `E` be a CM field, `w` a finite place of `E` with `conj w ≠ w`, and `ι_w : GL_n(E_w) → G_f` the
embedding of the finite adelic unitary group at `w`
(`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`). For `g ∈ GL_n(E_w)` with integral entries this
file computes the lattice index `[L : L ∩ ι_w(g)⁻¹L]` of the standard lattice `L = Ôⁿ`
(`TauCeti.finiteAdelicUnitaryGroup.relIndexLattice`): it is `q_w ^ k`, where `q_w` is the norm of
`w` and `k` the order of `det g`, and `ι_w(g)⁻¹` has the same index.

Let `y ∈ GL_n(𝔸_f)` be `g` at `w` and `1` elsewhere, so that `ι_w(g) = y (y*)⁻¹`. The entries of `y`
and of `y*` are integral and `y*` is `1` away from `conj w`. So `L ∩ ι_w(g)⁻¹L = y* L`: at `conj w`
the condition `ι_w(g) x ∈ L` says `x ∈ y* L`, and at the other places it holds for all `x ∈ L`. In
other words `y*` is saturating for `ι_w(g)` (`Matrix.GeneralLinearGroup.IsSaturating`), and the
index is that of `det y*`, which is `q_w ^ k` by
`NumberField.FiniteAdeleRing.genIndex_det_ofAdicCompletionGL`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.isSaturating_ofSplitPlace`: `y*` is saturating for `ι_w(g)`.
* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace` and
  `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_inv`: the lattice indices of
  `ι_w(g)` and `ι_w(g)⁻¹`.
* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_scalar_zpow`: for a uniformizer `ϖ`
  at `w`, the lattice index of `ι_w(ϖ ^ z)` is `q_w ^ (n |z|)`.

## Attribution

Adapted from the computation of the multiplier in
`New.vacuumCoeff_ofSplitPlace_uniformizer_zpow` and the lemmas before it in
`src/Lib/SiegelWeil/RallisInner/SharpData.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There
`n = 1` and `g` is a power of a uniformizer.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  Matrix.GeneralLinearGroup NumberField NumberField.FiniteAdeleRing NumberField.IsCMField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing nonZeroDivisors

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {w : HeightOneSpectrum (𝓞 E)}

/-- **A saturating matrix for `ι_w(g)`.** Let `g ∈ GL_n(E_w)` have integral entries, at a place `w`
with `conj w ≠ w`, and let `y ∈ GL_n(𝔸_f)` be `g` at `w` and `1` elsewhere. Then the columns of `y*`
span `L ∩ ι_w(g)⁻¹L` for `L = Ôⁿ`. -/
theorem isSaturating_ofSplitPlace (hw : w.conjPlace ≠ w) {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) :
    IsSaturating (integralAdeles (𝓞 E) E) (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E])
      (star (ofAdicCompletionGL E w g)) := by
  have hy : (ofAdicCompletionGL E w g : Matrix ι ι 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix :=
    ofAdicCompletionGL_apply_mem_integralAdeles hg
  -- The idempotent adele `e` that is `1` at `conj w` and `0` elsewhere cuts out the place where
  -- `ι_w(g)` is not integral.
  let e : 𝔸ᶠ[E] := indicatorOne {w.conjPlace}
  have he : e ∈ integralAdeles (𝓞 E) E := indicatorOne_mem_integralAdeles _
  have hsmul {a : 𝔸ᶠ[E]} (ha : a ∈ integralAdeles (𝓞 E) E) :
      a • (1 : Matrix ι ι 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix :=
    fun i j ↦ by
      rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      exacts [by simpa using ha, by simp]
  refine ⟨fun i j ↦ ?_, ?_, (1 - e) • 1, hsmul (sub_mem (one_mem _) he),
    e • 1, hsmul he, ?_⟩
  · rw [Units.coe_star, Matrix.star_apply]
    exact star_mem_integralAdeles_iff.2 (ofAdicCompletionGL_apply_mem_integralAdeles hg j i)
  · rwa [← Units.val_mul, coe_ofSplitPlace, inv_mul_cancel_right]
  · -- `(y*)⁻¹ = (1 - e) + e ι_w(g)`, as `y* = 1` away from `conj w` and `y = 1` at `conj w`.
    rw [Matrix.smul_mul, Matrix.one_mul, coe_ofSplitPlace]
    ext i j v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
      FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply,
      apply_eq_map_proj_apply, map_mul, map_inv]
    by_cases hv : v = w.conjPlace
    · subst hv
      rw [map_proj_ofAdicCompletionGL_of_ne hw, indicatorOne_apply_of_mem (Set.mem_singleton _)]
      simp only [one_mul, sub_self, zero_mul, zero_add]
    · rw [map_proj_star_ofAdicCompletionGL_of_ne hv,
        indicatorOne_apply_of_notMem (by simpa using hv)]
      simp [Matrix.one_apply, apply_ite (fun a : 𝔸ᶠ[E] ↦ a v)]

omit [IsCMField E] in
/-- `genIndex_det_ofAdicCompletionGL` for a determinant of order `k ≥ 0`, with a natural number as
exponent. -/
private theorem genIndex_det_ofAdicCompletionGL_eq_pow {g : GL ι (w.adicCompletion E)} {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    genIndex E (det (ofAdicCompletionGL E w g) : 𝔸ᶠ[E]) = (w.asIdeal.absNorm : ℚ) ^ k := by
  rw [genIndex_det_ofAdicCompletionGL, hk, WithZero.log_exp, neg_neg, zpow_natCast]

/-- **The lattice index at a split place.** For `g ∈ GL_n(E_w)` with integral entries and
determinant of order `k`, at a place `w` with `conj w ≠ w`, the lattice `L ∩ ι_w(g)⁻¹L` has index
`q_w ^ k` in `L = Ôⁿ`. -/
theorem relIndexLattice_ofSplitPlace (hw : w.conjPlace ≠ w) {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    relIndexLattice (ofSplitPlace E ι w hw g) = w.asIdeal.absNorm ^ k := by
  have h := (isSaturating_ofSplitPlace hw hg).genIndex_det_eq_relIndex_comap
  have hstar : (det (star (ofAdicCompletionGL E w g)) : 𝔸ᶠ[E]) =
      star (det (ofAdicCompletionGL E w g) : 𝔸ᶠ[E]) := by
    rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply]
    exact Matrix.det_conjTranspose _
  rw [hstar, genIndex_star, genIndex_det_ofAdicCompletionGL_eq_pow hk, ← relIndexLattice_def] at h
  exact_mod_cast h.symm

/-- The lattice `L ∩ ι_w(g)L`, for `g` as in `relIndexLattice_ofSplitPlace`, has the same index
`q_w ^ k` in `L = Ôⁿ` as `L ∩ ι_w(g)⁻¹L`. -/
theorem relIndexLattice_ofSplitPlace_inv (hw : w.conjPlace ≠ w) {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    relIndexLattice (ofSplitPlace E ι w hw g)⁻¹ = w.asIdeal.absNorm ^ k := by
  have h := (isSaturating_ofSplitPlace hw hg).inv.genIndex_det_eq_relIndex_comap
  have hy : (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) * star (ofAdicCompletionGL E w g) =
      ofAdicCompletionGL E w g := by
    rw [coe_ofSplitPlace, inv_mul_cancel_right]
  rw [hy, genIndex_det_ofAdicCompletionGL_eq_pow hk, ← Subgroup.coe_inv, ← relIndexLattice_def] at h
  exact_mod_cast h.symm

/-- **The lattice index of `ι_w(ϖ ^ z)`**, where `ϖ ^ z` is a scalar matrix of size `n` and `ϖ`
a uniformizer at a place `w` with `conj w ≠ w`, is `q_w ^ (n |z|)`. -/
theorem relIndexLattice_ofSplitPlace_scalar_zpow (hw : w.conjPlace ≠ w)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : Valued.v (ϖ : w.adicCompletion E) = WithZero.exp (-1))
    (z : ℤ) :
    relIndexLattice (ofSplitPlace E ι w hw (GeneralLinearGroup.scalar ι (ϖ ^ z))) =
      w.asIdeal.absNorm ^ (Fintype.card ι * z.natAbs) := by
  have hϖ_mem : (ϖ : w.adicCompletion E) ∈ w.adicCompletionIntegers E := by
    rw [mem_adicCompletionIntegers, hϖ, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  have hint (n : ℕ) (i j : ι) :
      (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ)) : Matrix ι ι (w.adicCompletion E)) i j ∈
        w.adicCompletionIntegers E := by
    rw [zpow_natCast, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply,
      Units.val_pow_eq_pow_val]
    split_ifs
    exacts [pow_mem hϖ_mem n, zero_mem _]
  have hdet (n : ℕ) :
      Valued.v (GeneralLinearGroup.det (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ))) :
        w.adicCompletion E) = WithZero.exp (-((Fintype.card ι * n : ℕ) : ℤ)) := by
    rw [valuation_det_scalar_zpow hϖ, Nat.cast_mul]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.natAbs_natCast]
    exact relIndexLattice_ofSplitPlace hw (hint n) (hdet n)
  · rw [_root_.zpow_neg, map_inv, map_inv, Int.natAbs_neg, Int.natAbs_natCast]
    exact relIndexLattice_ofSplitPlace_inv hw (hint n) (hdet n)

end TauCeti.finiteAdelicUnitaryGroup
