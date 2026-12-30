/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar.Membership
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Star
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# Lattice indices and finite multipliers at a split place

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
index is that of `det y*`, which equals that of `det y`. This determinant is the finite idele with
component `det g` at `w` and `1` elsewhere
(`IsDedekindDomain.FiniteAdeleRing.det_ofAdicCompletionGL`), so its index is `q_w ^ k`
(`NumberField.FiniteAdeleRing.genIndex_unitsOfAdicCompletion`). The same saturating matrix gives
`Δ_f(ι_w(g) ι_w(h)) = Δ_f(ι_w(g)) Δ_f(ι_w(h))` for integral `g` and `h`. In particular,
`Δ_f(ι_w(g)^k) = Δ_f(ι_w(g))^k` for integral `g` and natural `k`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.isSaturating_ofSplitPlace`: `y*` is saturating for `ι_w(g)`.
* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace` and
  `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_inv`: the lattice indices of
  `ι_w(g)` and `ι_w(g)⁻¹`.
* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_scalar_zpow`: for a uniformizer `ϖ`
  at `w`, the lattice index of `ι_w(ϖ ^ z)` is `q_w ^ (n |z|)`.
* `TauCeti.WeilData.finMultiplier_mul_ofSplitPlace` and
  `TauCeti.WeilData.finMultiplier_pow_ofSplitPlace`: the multiplier on the split embedding of local
  matrices with integral entries respects multiplication and natural powers.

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
open scoped NumberField.AdeleRing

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
  have hy : (ofAdicCompletionGL E w g : Matrix ι ι 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix := by
    rw [coe_ofAdicCompletionGL]
    exact Subalgebra.mem_matrix.2 (ofAdicCompletionMatrix_apply_mem_integralAdeles hg)
  -- The idempotent adele `e` that is `1` at `conj w` and `0` elsewhere cuts out the place where
  -- `ι_w(g)` is not integral.
  let e : 𝔸ᶠ[E] := indicatorOne {w.conjPlace}
  have he : e ∈ integralAdeles (𝓞 E) E := indicatorOne_mem_integralAdeles _
  have hsmul {a : 𝔸ᶠ[E]} (ha : a ∈ integralAdeles (𝓞 E) E) :
      a • (1 : Matrix ι ι 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix := by
    rw [Matrix.smul_one_eq_diagonal]
    exact Subalgebra.mem_matrix.2 <| Set.mem_matrix.1 <|
      (Matrix.diagonal_mem_matrix_iff (zero_mem (integralAdeles (𝓞 E) E))).2 fun _ ↦ ha
  refine ⟨Subalgebra.mem_matrix.2 fun i j ↦ ?_, ?_, (1 - e) • 1, hsmul (sub_mem (one_mem _) he),
    e • 1, hsmul he, ?_⟩
  · rw [Units.coe_star, Matrix.star_apply]
    exact star_mem_integralAdeles_iff.2 (Subalgebra.mem_matrix.1 hy j i)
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
/-- If `det g` has order `k ≥ 0`, the determinant of the element of `GL_n(𝔸_f)` with component `g`
at `w` and `1` elsewhere has generalised index `q_w ^ k`. -/
private theorem genIndex_det_ofAdicCompletionGL_eq_pow {g : GL ι (w.adicCompletion E)} {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    genIndex E (det (ofAdicCompletionGL E w g) : 𝔸ᶠ[E]) = (w.asIdeal.absNorm : ℚ) ^ k := by
  rw [det_ofAdicCompletionGL, genIndex_unitsOfAdicCompletion, hk, WithZero.log_exp, neg_neg,
    zpow_natCast]

/-- **The lattice index at a split place.** For `g ∈ GL_n(E_w)` with integral entries and
determinant of order `k`, at a place `w` with `conj w ≠ w`, the lattice `L ∩ ι_w(g)⁻¹L` has index
`q_w ^ k` in `L = Ôⁿ`. -/
theorem relIndexLattice_ofSplitPlace (hw : w.conjPlace ≠ w) {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    relIndexLattice (ofSplitPlace E ι w hw g) = w.asIdeal.absNorm ^ k := by
  have h := (isSaturating_ofSplitPlace hw hg).genIndex_det_eq_relIndex_comap
  rw [GeneralLinearGroup.det_star, Units.coe_star, genIndex_star,
    genIndex_det_ofAdicCompletionGL_eq_pow hk, ← relIndexLattice_def] at h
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
  have hϖ_mem : (ϖ : w.adicCompletion E) ∈ w.adicCompletionIntegers E :=
    (mem_adicCompletionIntegers _ _ _).mpr
      (hϖ.le.trans (WithZero.exp_le_one_iff.mpr (by decide)))
  have hint (n : ℕ) : ∀ i j,
      (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ)) : Matrix ι ι (w.adicCompletion E)) i j ∈
        w.adicCompletionIntegers E := by
    rw [zpow_natCast]
    refine coe_scalar_apply_mem ?_
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem hϖ_mem n
  have hdet (n : ℕ) :
      Valued.v (GeneralLinearGroup.det (GeneralLinearGroup.scalar ι (ϖ ^ (n : ℤ))) :
        w.adicCompletion E) = WithZero.exp (-((Fintype.card ι * n : ℕ) : ℤ)) := by
    rw [map_det_scalar_zpow hϖ, mul_neg_one, Nat.cast_mul]
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [Int.natAbs_natCast]
    exact relIndexLattice_ofSplitPlace hw (hint n) (hdet n)
  · rw [_root_.zpow_neg, map_inv, map_inv, Int.natAbs_neg, Int.natAbs_natCast]
    exact relIndexLattice_ofSplitPlace_inv hw (hint n) (hdet n)

end TauCeti.finiteAdelicUnitaryGroup

namespace TauCeti.WeilData

open finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {Φ : CMType E} (W : WeilData Φ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : HeightOneSpectrum (𝓞 E)}

/-- At a split place, the finite multiplier is multiplicative on the images of local invertible
matrices with integral entries. -/
theorem finMultiplier_mul_ofSplitPlace (hw : w.conjPlace ≠ w)
    {g h : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E)
    (hh : ∀ i j, (h : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) :
    W.finMultiplier
        ((ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) * (ofSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E])) =
      W.finMultiplier (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) *
        W.finMultiplier (ofSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) := by
  have hgh (i j : ι) : (↑(g * h) : Matrix ι ι (w.adicCompletion E)) i j ∈
      w.adicCompletionIntegers E := by
    rw [Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hg i k) (hh k j)
  rw [← Subgroup.coe_mul, ← map_mul, (isSaturating_ofSplitPlace hw hgh).finMultiplier_eq,
    (isSaturating_ofSplitPlace hw hg).finMultiplier_eq,
    (isSaturating_ofSplitPlace hw hh).finMultiplier_eq]
  simp only [map_mul, star_mul, Units.val_mul, mul_comm]

/-- At a split place, the finite multiplier of the embedded `k`-th power of a local invertible
matrix with integral entries equals the `k`-th power of its finite multiplier. -/
theorem finMultiplier_pow_ofSplitPlace (hw : w.conjPlace ≠ w)
    {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E)
    (k : ℕ) :
    W.finMultiplier ((ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) ^ k) =
      W.finMultiplier (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E]) ^ k := by
  have hg' : (g : Matrix ι ι (w.adicCompletion E)) ∈
      (w.adicCompletionIntegers E).toSubring.matrix := by
    simpa only [Subring.mem_matrix, ValuationSubring.mem_toSubring] using hg
  induction k with
  | zero => simp only [pow_zero, finMultiplier_one]
  | succ k ih =>
    have hk : ∀ i j, (↑(g ^ k) : Matrix ι ι (w.adicCompletion E)) i j ∈
        w.adicCompletionIntegers E := by
      rw [Units.val_pow_eq_pow_val]
      simpa only [Subring.mem_matrix, ValuationSubring.mem_toSubring] using pow_mem hg' k
    simpa only [pow_succ, map_pow, Subgroup.coe_pow, ih] using
      W.finMultiplier_mul_ofSplitPlace hw hk hg

end TauCeti.WeilData
