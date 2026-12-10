/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Integrality of the conjugate component of `ι_w(γ)`

Let `E` be a CM field, `w` a split finite place of `E` (`conj w ≠ w`), and
`ι_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) the embedding into the
finite adelic unitary group whose component at `conj w` is `(σ(g)⁻¹)ᵀ`, for the isomorphism
`σ : E_w ≃ E_{conj w}` extending the conjugation of `E`.

For `γ ∈ GL_n(E_w)` the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`,
this component is not integral when `ϖ` is not a unit, but it becomes integral after
multiplication by a scalar of absolute value at most `|ϖ|^{dim ker Ā}`, where `Ā` is the
reduction of `A`: if `ker Ā = 0` then `A` is invertible over `𝒪_w`, and otherwise `ϖ γ⁻¹` is the
image of `B`. This bounds the denominators of the Hecke elements `c_w^{-j} j_w(γᵀ)` at `conj w`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitPlace_apply_mul_mem`: the entries of
  the component of `ι_w(γ)` at `conj w`, multiplied by `x` with `|x| ≤ |ϖ|^{dim ker Ā}`, are
  integral.

## Attribution

Adapted from the integrality at the conjugate place in `New.Variety.invHeckeIsogeny_mem_GUPlus`
in `src/Lib/Shimura/HeckeTower/Model.lean` of the Riemann Hypothesis project of the Lean
community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean).
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField NumberField.IsCMField
  IsLocalRing Module

namespace TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)

/-- **The component of `ι_w(γ)` at `conj w`, up to a scalar.** Let `γ ∈ GL_n(E_w)` be the image
of an integral `A` with `A B = ϖ 1` for an integral `B`. For `x ∈ E_{conj w}` with
`|x| ≤ |ϖ|^{dim ker Ā}`, the entries of the component `(σ(γ)⁻¹)ᵀ` of `ι_w(γ)` at `conj w`,
multiplied by `x`, are integral. -/
theorem proj_conjPlace_ofSplitPlace_apply_mul_mem {ϖ : w.adicCompletionIntegers E}
    {A B : Matrix ι ι (w.adicCompletionIntegers E)} (hAB : A * B = ϖ • 1)
    {γ : GL ι (w.adicCompletion E)} (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ)
    {x : w.conjPlace.adicCompletion E}
    (hx : Valued.v x ≤ Valued.v (algebraMap _ (w.adicCompletion E) ϖ) ^
      finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer) (i k : ι) :
    (proj E ι w.conjPlace (ofSplitPlace E ι w hw γ) : Matrix ι ι _) i k * x ∈
      w.conjPlace.adicCompletionIntegers E := by
  set σ : w.adicCompletion E →+* w.conjPlace.adicCompletion E :=
    (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
      w.adicCompletion E →+* w.conjPlace.adicCompletion E)
  set f : w.adicCompletionIntegers E →+* w.conjPlace.adicCompletion E := σ.comp (algebraMap _ _)
  have hfv (y : w.adicCompletionIntegers E) :
      Valued.v (f y) = Valued.v (algebraMap _ (w.adicCompletion E) y) := by
    simp only [f, σ, RingHom.comp_apply, RingEquiv.coe_toRingHom, valued_adicCompletionCongr]
  set g := GeneralLinearGroup.map σ γ
  have hg : (g : Matrix ι ι _) = A.map f := by
    rw [GeneralLinearGroup.val_map_apply, ← hγ, Matrix.map_map, ← RingHom.coe_comp]
  rw [proj_conjPlace_ofSplitPlace, GeneralLinearGroup.coe_inverseTranspose, transpose_apply,
    mem_adicCompletionIntegers, map_mul]
  rcases Nat.eq_zero_or_pos (finrank (ResidueField (w.adicCompletionIntegers E)) A.residueKer)
    with hj | hj
  · -- `Ā` is injective, so `det A` is a unit and `det g • g⁻¹ = adj(A)` is integral
    rw [hj, pow_zero] at hx
    have hdet : Valued.v (f A.det) = 1 := by
      rw [hfv]
      exact (Valuation.valuationSubring.integers _).valuation_unit
        (residueKer_eq_bot_iff_isUnit_det.1 (Submodule.finrank_eq_zero.1 hj)).unit
    have he := congrFun₂ (GeneralLinearGroup.det_smul_coe_inv_eq_adjugate_map f hg) k i
    rw [Matrix.smul_apply, smul_eq_mul, hg, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      map_apply] at he
    have hv := congrArg Valued.v he
    rw [map_mul, hdet, one_mul, hfv] at hv
    exact mul_le_one' (hv.trans_le (A.adjugate k i).property) hx
  · -- `ϖ g⁻¹` is the image of `B`, and `|x| ≤ |ϖ|`
    have hB : B.map f = f ϖ • ((g⁻¹ : GL ι _) : Matrix ι ι _) := by
      have h := congrArg (·.map f) hAB
      simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul f),
        Matrix.map_one _ (map_zero f) (map_one f), ← hg] at h
      rw [← Units.inv_mul_cancel_left g (B.map f), h, Matrix.mul_smul, mul_one]
    have hv := congrArg Valued.v (congrFun₂ hB k i)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hfv, hfv] at hv
    rw [mul_comm]
    refine (mul_le_mul_left (hx.trans (pow_le_of_le_one zero_le ϖ.property hj.ne')) _).trans ?_
    rw [← hv]
    exact (B k i).property

end TauCeti.finiteAdelicUnitaryGroup
