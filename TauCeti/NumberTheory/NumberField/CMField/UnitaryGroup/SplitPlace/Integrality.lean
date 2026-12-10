/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Residue.Kernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic

/-!
# Integrality of the conjugate component of `ι_w(γ)`

Let `E` be a CM field, `w` a split finite place of `E` (`conj w ≠ w`), and
`ι_w : GL_n(E_w) → G_f` (`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) the embedding into the
finite adelic unitary group whose component at `conj w` is `(σ(g)⁻¹)ᵀ`, for the isomorphism
`σ : E_w ≃ E_{conj w}` extending the conjugation of `E`.

For `γ ∈ GL_n(E_w)` the image of an integral matrix `A` with `A B = ϖ 1` for an integral `B`,
this component is not integral when `ϖ` is not a unit, but it becomes integral after
multiplication by a scalar `x` with `|x| ≤ |ϖ|`, as `ϖ γ⁻¹` is the image of `B`. When the reduction
`Ā` of `A` is injective, `A` is invertible over `𝒪_w`, so the component is integral and any `x`
with `|x| ≤ 1` will do. This bounds the denominators of the Hecke elements `c_w^{-j} j_w(γᵀ)` at
`conj w`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup.proj_conjPlace_ofSplitPlace_apply_mul_mem`: the entries of
  the component of `ι_w(γ)` at `conj w`, multiplied by `x` with `|x| ≤ |ϖ|`, or with `|x| ≤ 1`
  when `ker Ā = 0`, are integral.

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
of an integral `A` with `A B = ϖ 1` for an integral `B`. For `x ∈ E_{conj w}` with `|x| ≤ |ϖ|`, or
with `|x| ≤ 1` when the reduction `Ā` is injective, the entries of the component `(σ(γ)⁻¹)ᵀ` of
`ι_w(γ)` at `conj w`, multiplied by `x`, are integral. -/
theorem proj_conjPlace_ofSplitPlace_apply_mul_mem {ϖ : w.adicCompletionIntegers E}
    {A B : Matrix ι ι (w.adicCompletionIntegers E)} (hAB : A * B = ϖ • 1)
    {γ : GL ι (w.adicCompletion E)} (hγ : A.map (algebraMap _ (w.adicCompletion E)) = γ)
    {x : w.conjPlace.adicCompletion E}
    (hx : Valued.v x ≤ Valued.v (algebraMap _ (w.adicCompletion E) ϖ) ∨
      A.residueKer = ⊥ ∧ Valued.v x ≤ 1) (i k : ι) :
    (proj E ι w.conjPlace (ofSplitPlace E ι w hw γ) : Matrix ι ι _) i k * x ∈
      w.conjPlace.adicCompletionIntegers E := by
  set σ : w.adicCompletion E →+* w.conjPlace.adicCompletion E :=
    (adicCompletionCongr w w.conjPlace (complexConj E).toRingEquiv (valuation_conjPlace w) :
      w.adicCompletion E →+* w.conjPlace.adicCompletion E)
  set f : w.adicCompletionIntegers E →+* w.conjPlace.adicCompletion E := σ.comp (algebraMap _ _)
  have hfv (y : w.adicCompletionIntegers E) :
      Valued.v (f y) = Valued.v (algebraMap _ (w.adicCompletion E) y) := by
    simp only [f, σ, RingHom.comp_apply, RingEquiv.coe_toRingHom, valued_adicCompletionCongr]
  rw [proj_conjPlace_ofSplitPlace, GeneralLinearGroup.coe_inverseTranspose, transpose_apply,
    mem_adicCompletionIntegers, map_mul]
  set g := GeneralLinearGroup.map σ γ
  have hg : (g : Matrix ι ι _) = A.map f := by
    rw [GeneralLinearGroup.val_map_apply, ← hγ, Matrix.map_map, ← RingHom.coe_comp]
  rcases hx with hx | ⟨hker, hx⟩
  · -- `ϖ g⁻¹` is the image of `B`, and `|x| ≤ |ϖ|`
    have hB : B.map f = f ϖ • ((g⁻¹ : GL ι _) : Matrix ι ι _) := by
      have h := congrArg (·.map f) hAB
      simp only [Matrix.map_mul, Matrix.map_smul' _ _ _ (map_mul f),
        Matrix.map_one _ (map_zero f) (map_one f), ← hg] at h
      rw [← Units.inv_mul_cancel_left g (B.map f), h, Matrix.mul_smul, mul_one]
    have hv := congrArg Valued.v (congrFun₂ hB k i)
    rw [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hfv, hfv] at hv
    rw [mul_comm]
    refine (mul_le_mul_left hx _).trans ?_
    rw [← hv]
    exact (B k i).property
  · -- `Ā` is injective, so `A` is a unit `a` of `M_n(𝒪_w)`, and `g⁻¹` is the image of `a⁻¹`
    set a := GeneralLinearGroup.mk'' A (residueKer_eq_bot_iff_isUnit_det.1 hker)
    have ha : GeneralLinearGroup.map f a = g :=
      Units.ext (by rw [GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'', hg])
    rw [← ha, ← map_inv, GeneralLinearGroup.val_map_apply, map_apply, hfv]
    exact mul_le_one' ((a⁻¹ : GL ι (w.adicCompletionIntegers E)) k i).property hx

end TauCeti.finiteAdelicUnitaryGroup
