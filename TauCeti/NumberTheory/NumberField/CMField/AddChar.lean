/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.SelfAdjointFiniteAdele.Embedding
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.Algebra.Group.AddChar.Star
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace

/-!
# Standard additive characters of the adeles of a CM field

The standard additive characters of the finite and infinite adeles of a CM field are invariant
under complex conjugation. At the infinite places this follows from invariance of the real part;
on the finite adeles it follows from invariance under transport along field isomorphisms.
Consequently, both characters are trivial on skew-adjoint adeles. These properties supply the
character identities used to construct adelic Heisenberg data from skew-hermitian forms.

For `β` in the maximal real subfield `E⁺`, the character `z ↦ ψ(zβ/2)` of the self-adjoint adeles
`ℝ^f × 𝔸_f⁺`, with `ψ = ψ_∞ ψ_f` the standard character of the adeles of `E`, is
`TauCeti.selfAdjointAdeleAddChar`. It is trivial on the image of `E⁺`
(`TauCeti.selfAdjointAdeleEmbedding`), as both of its factors there are `exp(∓2πi Tr_{E/ℚ}(aβ/2))`.

## Main results

* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_star` and
  `TauCeti.GlobalNumberFields.infiniteAdeleAddChar_star`: conjugation invariance of the standard
  characters.
* `TauCeti.GlobalNumberFields.infiniteAdeleTrace_star`: conjugation invariance of the infinite
  adelic trace.
* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_eq_one_of_mem_skewAdjoint` and
  `TauCeti.GlobalNumberFields.infiniteAdeleAddChar_eq_one_of_mem_skewAdjoint`: triviality on
  skew-adjoint adeles.
* `TauCeti.GlobalNumberFields.finiteAdeleAddChar_inv_two_smul_add_star`: `ψ_f` only sees the
  self-adjoint part, `ψ_f((x + conj x) / 2) = ψ_f(x)`.
* `TauCeti.GlobalNumberFields.infiniteAdeleAddChar_inv_two_smul_add_star`: the same for `ψ_∞`.
* `TauCeti.GlobalNumberFields.adeleAddChar_star` and
  `TauCeti.GlobalNumberFields.adeleAddChar_inv_two_smul_add_star`: conjugation and projection
  to the self-adjoint part preserve the standard character on the full adeles.
* `TauCeti.GlobalNumberFields.adeleAddChar_matrixProdTracePairing_conjTranspose`: `ψ(tr(T M*))` is
  `ψ(tr(T* M))` for a matrix `T` over `E` and an adelic matrix `M`.
* `TauCeti.selfAdjointAdeleAddChar`: the character `z ↦ ψ(zβ/2)` of the self-adjoint adeles.
* `TauCeti.selfAdjointAdeleAddChar_selfAdjointAdeleEmbedding`: it is trivial on `E⁺`.
* `TauCeti.continuous_selfAdjointAdeleAddChar`: it is continuous, and
  `TauCeti.selfAdjointAdeleAddChar_add_apply`: it is additive in `β`.
* `TauCeti.CMType.prod_exp_two_pi_I_mul_sub_conj_eq_infiniteAdeleAddChar_inv`: the product over
  the infinite places of `exp (2πi Φ_v(a) - conj (2πi Φ_v(a)))` equals `(ψ_∞(a))⁻¹`.

## Attribution

`TauCeti.continuous_selfAdjointAdeleAddChar` and `TauCeti.selfAdjointAdeleAddChar_add_apply` are
steps of the Fourier coefficient computation in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6` (Apache 2.0), which descends from
https://github.com/lsernau/grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsDedekindDomain Matrix NumberField
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

namespace TauCeti.GlobalNumberFields

/-! ### Invariance of the standard characters under conjugation -/

/-- The standard character `ψ_f` of the finite adeles of a CM field is invariant under
conjugation. -/
@[simp]
theorem finiteAdeleAddChar_star (a : 𝔸ᶠ[E]) :
    finiteAdeleAddChar E (star a) = finiteAdeleAddChar E a := by
  rw [← IsCMField.finiteAdeleConj_apply, IsCMField.finiteAdeleConj_def,
    finiteAdeleAddChar_finiteAdeleEquiv]

/-- The standard character `ψ_f` of the finite adeles of a CM field is trivial on the skew-adjoint
finite adeles. -/
theorem finiteAdeleAddChar_eq_one_of_mem_skewAdjoint {a : 𝔸ᶠ[E]} (ha : a ∈ skewAdjoint 𝔸ᶠ[E]) :
    finiteAdeleAddChar E a = 1 :=
  letI : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  AddChar.map_eq_one_of_mem_skewAdjoint E _ finiteAdeleAddChar_star ha

/-- The standard character `ψ_f` of the finite adeles of a CM field only sees the self-adjoint part:
`ψ_f((x + conj x) / 2) = ψ_f(x)`. -/
theorem finiteAdeleAddChar_inv_two_smul_add_star (x : 𝔸ᶠ[E]) :
    finiteAdeleAddChar E ((2 : E)⁻¹ • (x + star x)) = finiteAdeleAddChar E x :=
  letI : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  AddChar.map_invOf_two_smul_add_star E _ finiteAdeleAddChar_star x

/-- The trace of the infinite adeles of a CM field is invariant under conjugation. -/
@[simp]
theorem infiniteAdeleTrace_star (a : InfiniteAdeleRing E) :
    infiniteAdeleTrace E (star a) = infiniteAdeleTrace E a := by
  simp only [infiniteAdeleTrace_apply, InfiniteAdeleRing.extensionEmbedding_star_apply,
    Complex.conj_re]

/-- The standard character `ψ_∞` of the infinite adeles of a CM field is invariant under
conjugation. -/
@[simp]
theorem infiniteAdeleAddChar_star (a : InfiniteAdeleRing E) :
    infiniteAdeleAddChar E (star a) = infiniteAdeleAddChar E a := by
  rw [infiniteAdeleAddChar_apply, infiniteAdeleAddChar_apply, infiniteAdeleTrace_star]

/-- The standard character `ψ_∞` of the infinite adeles of a CM field is trivial on the
skew-adjoint infinite adeles. -/
theorem infiniteAdeleAddChar_eq_one_of_mem_skewAdjoint {a : InfiniteAdeleRing E}
    (ha : a ∈ skewAdjoint (InfiniteAdeleRing E)) : infiniteAdeleAddChar E a = 1 :=
  letI : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  AddChar.map_eq_one_of_mem_skewAdjoint E _ infiniteAdeleAddChar_star ha

/-- The standard character `ψ_∞` of the infinite adeles of a CM field only sees the self-adjoint
part: `ψ_∞((x + conj x) / 2) = ψ_∞(x)`. -/
theorem infiniteAdeleAddChar_inv_two_smul_add_star (x : InfiniteAdeleRing E) :
    infiniteAdeleAddChar E ((2 : E)⁻¹ • (x + star x)) = infiniteAdeleAddChar E x :=
  letI : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  AddChar.map_invOf_two_smul_add_star E _ infiniteAdeleAddChar_star x

/-- The standard additive character on the adeles is invariant under componentwise conjugation. -/
@[simp]
theorem adeleAddChar_star (a : 𝔸[E]) :
    adeleAddChar E (star a.1, star a.2) = adeleAddChar E a := by
  rw [adeleAddChar_apply, adeleAddChar_apply, infiniteAdeleAddChar_star, finiteAdeleAddChar_star]

/-- The standard additive character on the adeles only sees the self-adjoint part, taken in each
component: `ψ((a + conj a) / 2) = ψ(a)`. -/
theorem adeleAddChar_inv_two_smul_add_star (a : 𝔸[E]) :
    adeleAddChar E ((2 : E)⁻¹ • (a.1 + star a.1), (2 : E)⁻¹ • (a.2 + star a.2)) =
      adeleAddChar E a := by
  rw [adeleAddChar_apply, adeleAddChar_apply, infiniteAdeleAddChar_inv_two_smul_add_star,
    finiteAdeleAddChar_inv_two_smul_add_star]

/-- For a matrix `T` over a CM field and an adelic matrix `M`, given by its archimedean and finite
components, `ψ(tr(T M*)) = ψ(tr(T* M))` for the standard character `ψ` of the adeles. -/
theorem adeleAddChar_matrixProdTracePairing_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (T : Matrix n m E) (M : Matrix n m (InfiniteAdeleRing E) × Matrix n m 𝔸ᶠ[E]) :
    adeleAddChar E (matrixProdTracePairing T (M.1ᴴ, M.2ᴴ)) =
      adeleAddChar E (matrixProdTracePairing Tᴴ M) := by
  simp only [matrixProdTracePairing_apply, adeleAddChar_apply]
  rw [← infiniteAdeleAddChar_star, ← finiteAdeleAddChar_star]
  simp only [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    trace_mul_comm M.1, trace_mul_comm M.2, conjTranspose_map _ fun x ↦ algebraMap_star_comm x]

end TauCeti.GlobalNumberFields

/-! ### The character `z ↦ ψ(zβ/2)` of the self-adjoint adeles -/

open NumberField.IsCMField TauCeti.GlobalNumberFields

namespace TauCeti

local notation3 "E⁺" => maximalRealSubfield E

variable (E) in
/-- For `β ∈ E⁺`, the character `z ↦ ψ(zβ/2)` of the self-adjoint adeles `ℝ^f × 𝔸_f⁺` of a CM
field, with `ψ = ψ_∞ ψ_f` the standard character of the adeles of `E`: at a self-adjoint adele with
real components `x_v` and finite part `y` it is `exp(-2πi ∑_v x_v Re Φ_v(β)) · ψ_f(β y / 2)`, the
local trace at the complex place `v` of `x_v Φ_v(β) / 2` being `x_v Re Φ_v(β)`. -/
def selfAdjointAdeleAddChar (β : E⁺) :
    AddChar ((InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) Circle where
  toFun z := Real.fourierChar (-∑ v, z.1 v * (v.embedding (β : E)).re) *
    finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (2⁻¹ * β) * z.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' z w := by
    simp only [Prod.fst_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add,
      AddChar.map_add_eq_mul, Prod.snd_add, AddMemClass.coe_add, mul_add]
    exact mul_mul_mul_comm _ _ _ _

/-- The defining formula of `selfAdjointAdeleAddChar`. -/
theorem selfAdjointAdeleAddChar_apply (β : E⁺) (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    selfAdjointAdeleAddChar E β z = Real.fourierChar (-∑ v, z.1 v * (v.embedding (β : E)).re) *
      finiteAdeleAddChar E (algebraMap E 𝔸ᶠ[E] (2⁻¹ * β) * z.2) :=
  (rfl)

/-- For `β = 0` the character `z ↦ ψ(zβ/2)` is trivial. -/
@[simp]
theorem selfAdjointAdeleAddChar_zero : selfAdjointAdeleAddChar E 0 = 1 := by
  ext z
  simp [selfAdjointAdeleAddChar_apply]

/-- **`z ↦ ψ(zβ/2)` is trivial on `E⁺`**: at `a ∈ E⁺` its two factors are
`exp(∓2πi Tr_{E/ℚ}(aβ/2))`. -/
@[simp]
theorem selfAdjointAdeleAddChar_selfAdjointAdeleEmbedding (β a : E⁺) :
    selfAdjointAdeleAddChar E β (selfAdjointAdeleEmbedding E a) = 1 := by
  -- the real part is `Tr_{E/ℚ}(β a / 2)`: every place of `E` is complex, `Φ_v` is real on `E⁺`
  have h_sum : ∑ v : InfinitePlace E, (v.embedding (a : E)).re * (v.embedding (β : E)).re =
      (Algebra.trace ℚ E (2⁻¹ * β * a) : ℝ) := by
    -- `2⁻¹ ∈ E` is the image of `2⁻¹ ∈ ℚ`, so `Tr_{E/ℚ}(2⁻¹ x) = 2⁻¹ Tr_{E/ℚ}(x)`
    have h_half : (2⁻¹ : E) = algebraMap ℚ E 2⁻¹ := by rw [map_inv₀, map_ofNat]
    calc ∑ v : InfinitePlace E, (v.embedding (a : E)).re * (v.embedding (β : E)).re
        = (Algebra.trace ℚ E (a * β) : ℝ) / 2 :=
          NumberField.InfinitePlace.sum_re_embedding_mul_re_embedding_eq_trace_div_two a β
      _ = (Algebra.trace ℚ E (2⁻¹ * β * a) : ℝ) := by
          rw [h_half, mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (β : E)]
          push_cast
          ring
  rw [selfAdjointAdeleAddChar_apply, coe_selfAdjointAdeleEmbedding_snd, ← map_mul,
    finiteAdeleAddChar_algebraMap, numberFieldTraceChar_apply]
  simp only [selfAdjointAdeleEmbedding_fst, h_sum, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]

/-- The character `z ↦ ψ(zβ/2)` is additive in `β`. -/
theorem selfAdjointAdeleAddChar_add_apply (β β' : E⁺)
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    selfAdjointAdeleAddChar E (β + β') z =
      selfAdjointAdeleAddChar E β z * selfAdjointAdeleAddChar E β' z := by
  simp only [selfAdjointAdeleAddChar_apply, Subfield.coe_add, map_add, Complex.add_re, mul_add,
    Finset.sum_add_distrib, neg_add, AddChar.map_add_eq_mul, add_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The character `z ↦ ψ(zβ/2)` of the self-adjoint adeles is continuous. -/
theorem continuous_selfAdjointAdeleAddChar (β : E⁺) :
    Continuous fun z ↦ (selfAdjointAdeleAddChar E β z : ℂ) := by
  simp only [selfAdjointAdeleAddChar_apply, Circle.coe_mul]
  refine Continuous.mul ?_ ?_
  · exact continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (by fun_prop))
  · exact continuous_subtypeVal.comp (continuous_finiteAdeleAddChar.comp
      (continuous_const.mul (continuous_subtypeVal.comp continuous_snd)))

end TauCeti

namespace TauCeti.CMType

open scoped ComplexConjugate

omit [IsCMField E] in
/-- **The inverse standard archimedean character of a number field with a CM type.** Reading an
infinite adele `a` in `ℂ` through the embeddings `Φ_v` of a CM type `Φ`, the product over the
infinite places of `exp (2πi Φ_v(a) - conj (2πi Φ_v(a)))` equals
`((infiniteAdeleAddChar E a : Circle) : ℂ)⁻¹`. -/
theorem prod_exp_two_pi_I_mul_sub_conj_eq_infiniteAdeleAddChar_inv (Φ : CMType E)
    (a : InfiniteAdeleRing E) :
    ∏ v : InfinitePlace E,
        Complex.exp (2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v a -
          conj (2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v a)) =
      ((infiniteAdeleAddChar E a : Circle) : ℂ)⁻¹ := by
  have : IsTotallyComplex E := CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  have hterm (v : InfinitePlace E) :
      Complex.exp (2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v a -
          conj (2 * Real.pi * Complex.I * Φ.infiniteAdeleToComplex v a)) =
        Complex.exp (2 * Real.pi * Complex.I *
          (2 * (InfinitePlace.Completion.extensionEmbedding v (a v)).re : ℝ)) := by
    rw [← CMType.re_completionEmbedding Φ v, ← CMType.infiniteAdeleToComplex_apply]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    have hadd : Φ.infiniteAdeleToComplex v a + conj (Φ.infiniteAdeleToComplex v a) =
        ((2 * (Φ.infiniteAdeleToComplex v a).re : ℝ) : ℂ) := by
      rw [Complex.add_conj]
    linear_combination 2 * Real.pi * Complex.I * hadd
  simp only [hterm, ← Complex.exp_sum, infiniteAdeleAddChar_apply, infiniteAdeleTrace_apply,
    IsTotallyComplex.mult_eq, Real.fourierChar_apply, ← Complex.exp_neg]
  congr 1
  push_cast
  simp only [mul_neg, neg_mul, neg_neg, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

end TauCeti.CMType
