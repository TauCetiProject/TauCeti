/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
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
index is that of `det y*`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.isSaturating_ofSplitPlace`: `y*` is saturating for `ι_w(g)`.
* `NumberField.FiniteAdeleRing.genIndex_det_ofAdicCompletionGL`: the generalised index of `det y`
  is `q_w ^ k`.
* `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace` and
  `TauCeti.finiteAdelicUnitaryGroup.relIndexLattice_ofSplitPlace_inv`: the lattice indices of
  `ι_w(g)` and `ι_w(g)⁻¹`.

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

omit [IsCMField E] in
/-- The component at `v` of an entry of `M ∈ GL_n(𝔸_f)` is the entry of the component of `M`. -/
private theorem apply_eq_map_proj_apply (M : GL ι 𝔸ᶠ[E]) (v : HeightOneSpectrum (𝓞 E)) (i j : ι) :
    ((M : Matrix ι ι 𝔸ᶠ[E]) i j) v =
      (GeneralLinearGroup.map (FiniteAdeleRing.proj E v : _ →+* v.adicCompletion E) M :
        Matrix ι ι (v.adicCompletion E)) i j := by
  simp only [GeneralLinearGroup.map_apply, RingHom.coe_coe, FiniteAdeleRing.proj_apply]

omit [IsCMField E] in
/-- The element of `GL_n(𝔸_f)` with component `g` at `w` and `1` elsewhere has integral entries if
`g` has. -/
private theorem ofAdicCompletionGL_apply_mem {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E)
    (i j : ι) :
    (ofAdicCompletionGL E w g : Matrix ι ι 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E := by
  refine mem_integralAdeles.2 fun v ↦ ?_
  rw [apply_eq_map_proj_apply]
  obtain rfl | hv := eq_or_ne v w
  · rw [map_proj_ofAdicCompletionGL_self]
    exact hg i j
  · rw [map_proj_ofAdicCompletionGL_of_ne hv, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]

/-- **A saturating matrix for `ι_w(g)`.** Let `g ∈ GL_n(E_w)` have integral entries, at a place `w`
with `conj w ≠ w`, and let `y ∈ GL_n(𝔸_f)` be `g` at `w` and `1` elsewhere. Then the columns of `y*`
span `L ∩ ι_w(g)⁻¹L` for `L = Ôⁿ`. -/
theorem isSaturating_ofSplitPlace (hw : w.conjPlace ≠ w) {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) :
    IsSaturating (integralAdeles (𝓞 E) E) (ofSplitPlace E ι w hw g : GL ι 𝔸ᶠ[E])
      (star (ofAdicCompletionGL E w g)) := by
  set y := ofAdicCompletionGL E w g
  have hy : (y : Matrix ι ι 𝔸ᶠ[E]) ∈ (integralAdeles (𝓞 E) E).matrix :=
    ofAdicCompletionGL_apply_mem hg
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
    exact star_mem_integralAdeles_iff.2 (ofAdicCompletionGL_apply_mem hg j i)
  · rwa [← Units.val_mul, coe_ofSplitPlace, inv_mul_cancel_right]
  · -- `(y*)⁻¹ = (1 - e) + e ι_w(g)`, as `y* = 1` away from `conj w` and `y = 1` at `conj w`.
    rw [Matrix.smul_mul, Matrix.one_mul, coe_ofSplitPlace]
    ext i j v
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, FiniteAdeleRing.add_apply,
      FiniteAdeleRing.mul_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply,
      apply_eq_map_proj_apply, map_mul, map_inv]
    by_cases hv : v = w.conjPlace
    · subst hv
      rw [map_proj_ofAdicCompletionGL_of_ne hw, one_mul,
        indicatorOne_apply_of_mem (Set.mem_singleton _), sub_self, zero_mul, zero_add, one_mul]
    · rw [map_proj_star_ofAdicCompletionGL_of_ne hv, inv_one,
        indicatorOne_apply_of_notMem (by simpa using hv), sub_zero, one_mul, zero_mul, add_zero,
        Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> rfl

omit [IsCMField E] in
/-- The generalised index of the determinant of `y`, for `y ∈ GL_n(𝔸_f)` with component `g` at `w`
and `1` elsewhere, is the power of the norm of `w` given by the order of `det g`. -/
theorem _root_.NumberField.FiniteAdeleRing.genIndex_det_ofAdicCompletionGL
    {g : GL ι (w.adicCompletion E)} {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    genIndex E (det (ofAdicCompletionGL E w g) : 𝔸ᶠ[E]) = (w.asIdeal.absNorm : ℚ) ^ k := by
  have hdet (v : HeightOneSpectrum (𝓞 E)) : unitsProj E v (det (ofAdicCompletionGL E w g)) =
      det (GeneralLinearGroup.map (FiniteAdeleRing.proj E v : _ →+* v.adicCompletion E)
        (ofAdicCompletionGL E w g)) :=
    Units.ext <| by
      rw [GeneralLinearGroup.map_det, coe_unitsProj_apply]
      exact (FiniteAdeleRing.proj_apply v _).symm
  have h : det (ofAdicCompletionGL E w g) = unitsOfAdicCompletion E w (det g) := by
    refine ((eq_unitsOfAdicCompletion_iff w _).2 fun v hv ↦ ?_).trans ?_
    · rw [hdet, map_proj_ofAdicCompletionGL_of_ne hv, map_one]
    · rw [hdet, map_proj_ofAdicCompletionGL_self]
  rw [h, genIndex_units, toFractionalIdeal_unitsOfAdicCompletion, hk, WithZero.log_exp, neg_neg,
    zpow_natCast, Units.val_pow_eq_pow_val, map_pow, coe_unitOfPrime,
    FractionalIdeal.coeIdeal_absNorm]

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
  rw [hstar, genIndex_star, genIndex_det_ofAdicCompletionGL hk, ← relIndexLattice_def] at h
  exact_mod_cast h.symm

/-- The lattice `L ∩ ι_w(g)L`, for `g` as in `relIndexLattice_ofSplitPlace`, has the same index
`q_w ^ k` in `L = Ôⁿ` as `L ∩ ι_w(g)⁻¹L`. -/
theorem relIndexLattice_ofSplitPlace_inv (hw : w.conjPlace ≠ w) {g : GL ι (w.adicCompletion E)}
    (hg : ∀ i j, (g : Matrix ι ι (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E) {k : ℕ}
    (hk : Valued.v (det g : w.adicCompletion E) = WithZero.exp (-(k : ℤ))) :
    relIndexLattice (ofSplitPlace E ι w hw g)⁻¹ = w.asIdeal.absNorm ^ k := by
  have h := (isSaturating_ofSplitPlace hw hg).inv.genIndex_det_eq_relIndex_comap
  rw [coe_ofSplitPlace, inv_mul_cancel_right, genIndex_det_ofAdicCompletionGL hk,
    ← coe_ofSplitPlace hw, ← Subgroup.coe_inv, ← relIndexLattice_def] at h
  exact_mod_cast h.symm

end TauCeti.finiteAdelicUnitaryGroup
