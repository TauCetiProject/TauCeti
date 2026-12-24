/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix

/-!
# The Gram phase and the norm phase of a self-adjoint adele

Let `E` be a CM field with additive character `ψ` of its adeles. A self-adjoint adele
`z = (z_∞, z_f) ∈ ℝ^{∞} × 𝔸_f⁺`, read as a scalar `p × p` matrix, gives the **Gram phase**
`X ↦ ψ(½ tr(z X* X))` on adelic `n′ × p` matrices (`TauCeti.gramChar`). It is quadratic in `X`,
and for fixed `X` an additive character of `z`; it is the multiplier by which the unipotent
element `n(0, z)` of a complete splitting acts in the Schrödinger model, on the data of
`Hom(V, T)` for `T` of rank `n′` with trivial signs, such as the standard definite space.
For `α ∈ E` the **norm phase** `x ↦ ψ(z (x* x − α) / 2)` on adelic vectors
(`TauCeti.normPhase`) is the multiplier of the action twisted by the Fourier character
`z ↦ ψ(-zα/2)`: for `α ∈ E⁺` it is the Gram phase times `ψ(-zα/2)`
(`TauCeti.normPhase_eq_gramChar_mul`).

## Main definitions

* `TauCeti.gramChar`: the phase `X ↦ ψ(½ tr(z X* X))` of adelic `n′ × p` matrices.
* `TauCeti.normPhase`: the phase `x ↦ ψ(z (x* x − α) / 2)` on `𝔸^ι`.

## Main results

* `TauCeti.infiniteAdeleAddChar_half_trace_smul_one`,
  `TauCeti.finiteAdeleAddChar_half_trace_smul_one`: the archimedean and finite characters at
  `½ tr(c X* X)` for a scalar `c`.
* `TauCeti.gramChar_add`, `TauCeti.gramChar_zero_left`: the Gram phase is a character of `z`.
* `TauCeti.gramChar_map_algebraMap`: at a rational matrix `ξ` with `tr(ξ* ξ) = c ∈ E⁺`, the Gram
  phase is `z ↦ ψ(zc/2)`.
* `TauCeti.normPhase_add`, `TauCeti.normPhase_zero`: the norm phase is a character of `z`.
* `TauCeti.normPhase_eq_gramChar_mul`: for `α ∈ E⁺` the norm phase is the Gram phase times
  `ψ(-zα/2)`.

## Attribution

Adapted from the Fourier coefficient computation of
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
phases are written for one vector in a product of copies of `ℂ`; here they are stated for adelic
matrices.
-/

public section
noncomputable section

open Matrix NumberField NumberField.IsCMField IsDedekindDomain
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **The archimedean character at a real scalar**: for an infinite adele `c` with real
components `r_v` and an adelic `n′ × p` matrix `X`,
`ψ_∞(½ tr(c Xᴴ X)) = 𝐞(-∑_v r_v ∑_{i,j} ‖X_{ij,v}‖²)`. -/
theorem infiniteAdeleAddChar_half_trace_smul_one {n' p : Type*} [Fintype n'] [Fintype p]
    [DecidableEq p] {c : InfiniteAdeleRing E} {r : InfinitePlace E → ℝ}
    (hc : ∀ v, infiniteAdeleToComplex E v c = r v) (X : Matrix n' p (InfiniteAdeleRing E)) :
    infiniteAdeleAddChar E (⅟2 * ((c • (1 : Matrix p p _)) * (Xᴴ * X)).trace) =
      Real.fourierChar (-∑ v, r v * ∑ i, ∑ j, ‖X i j v‖ ^ 2) := by
  simp only [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
    infiniteAdeleAddChar_half_mul, map_mul, hc, infiniteAdeleToComplex_trace_conjTranspose_mul_self,
    Complex.re_ofReal_mul, Complex.ofReal_re]

/-- **The finite character at a scalar**:
`ψ_f(½ tr(c Xᴴ X)) = ψ_f(2⁻¹ c ∑_{i,j} star(X_{ij}) X_{ij})`. -/
theorem finiteAdeleAddChar_half_trace_smul_one {n' p : Type*} [Fintype n'] [Fintype p]
    [DecidableEq p] (c : 𝔸ᶠ[E]) (X : Matrix n' p 𝔸ᶠ[E]) :
    finiteAdeleAddChar E (⅟2 * ((c • (1 : Matrix p p _)) * (Xᴴ * X)).trace) =
      finiteAdeleAddChar E ((2 : E)⁻¹ • (c * ∑ i, ∑ j, star (X i j) * X i j)) := by
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
    FiniteAdeleRing.invOf_two_eq_algebraMap, invOf_eq_inv, Algebra.smul_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm (γ := p)]

/-- The **Gram phase** `X ↦ ψ(½ tr(z X* X))` of the self-adjoint adele `z`, on adelic
`n′ × p` matrices, with `z` read as a scalar matrix. It is quadratic in `X` and, for fixed `X`, an
additive character of `z` (`TauCeti.gramChar_add`). -/
def gramChar {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) : ℂ :=
  (infiniteAdeleAddChar E
      (⅟2 * ((infiniteAdeleOfReals E z.1 • (1 : Matrix p p _)) * (X.1ᴴ * X.1)).trace) : ℂ) *
    (finiteAdeleAddChar E (⅟2 * (((z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p _)) * (X.2ᴴ * X.2)).trace) : ℂ)

/-- The defining formula of `gramChar`. -/
theorem gramChar_def {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    gramChar z X =
      (infiniteAdeleAddChar E
          (⅟2 * ((infiniteAdeleOfReals E z.1 • (1 : Matrix p p _)) * (X.1ᴴ * X.1)).trace) : ℂ) *
        (finiteAdeleAddChar E
          (⅟2 * (((z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p _)) * (X.2ᴴ * X.2)).trace) : ℂ) :=
  (rfl)

/-- The Gram phase is multiplicative in the self-adjoint adele. -/
theorem gramChar_add {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z w : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    gramChar (z + w) X = gramChar z X * gramChar w X := by
  simp only [gramChar_def, Prod.fst_add, Prod.snd_add, map_add, AddMemClass.coe_add, add_smul,
    Matrix.add_mul, trace_add, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The Gram phase of the zero adele is one. -/
@[simp]
theorem gramChar_zero_left {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    gramChar 0 X = 1 := by
  simp [gramChar_def]

/-- The Gram phase is one at the zero matrix. -/
@[simp]
theorem gramChar_zero_right {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    gramChar (n' := n') (p := p) z 0 = 1 := by
  simp [gramChar_def]

/-- The Gram phase has absolute value one. -/
@[simp]
theorem norm_gramChar {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    ‖gramChar z X‖ = 1 := by
  simp [gramChar_def]

/-- **The Gram phase at a rational matrix with Gram trace `c`** is `z ↦ ψ(zc/2)`. -/
theorem gramChar_map_algebraMap {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) (ξ : Matrix n' p E)
    {c : maximalRealSubfield E} (hc : (ξᴴ * ξ).trace = (c : E)) :
    gramChar z (ξ.map (algebraMap E (InfiniteAdeleRing E)), ξ.map (algebraMap E 𝔸ᶠ[E])) =
      selfAdjointAdeleAddChar E c z := by
  simp only [gramChar_def, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
    Matrix.trace_conjTranspose_map_mul_map, hc]
  rw [infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap, selfAdjointAdeleAddChar_apply,
    FiniteAdeleRing.invOf_two_eq_algebraMap, invOf_eq_inv]
  congr 3
  rw [map_mul (algebraMap E 𝔸ᶠ[E])]
  ring

/-- The **norm phase** `ψ(z (x* x − α) / 2)` of the Fourier coefficient at `α`, on vectors of
`𝔸^ι`: `𝐞(-∑_v z_v (∑_i ‖x_{i,v}‖² − Re Φ_v(α)))` at the infinite places and
`ψ_f(z (x* x − α) / 2)` at the finite places. -/
def normPhase {ι : Type*} [Fintype ι] (α : E) (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) : ℂ :=
  (Real.fourierChar (-∑ v, z.1 v * (∑ i, ‖x.1 i v‖ ^ 2 - (v.embedding α).re)) : ℂ) *
    finiteAdeleAddChar E ((2 : E)⁻¹ • ((z.2 : 𝔸ᶠ[E]) * (star x.2 ⬝ᵥ x.2 - algebraMap E 𝔸ᶠ[E] α)))

/-- The defining formula of `normPhase`. -/
theorem normPhase_def {ι : Type*} [Fintype ι] (α : E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    normPhase α z x =
      (Real.fourierChar (-∑ v, z.1 v * (∑ i, ‖x.1 i v‖ ^ 2 - (v.embedding α).re)) : ℂ) *
        finiteAdeleAddChar E
          ((2 : E)⁻¹ • ((z.2 : 𝔸ᶠ[E]) * (star x.2 ⬝ᵥ x.2 - algebraMap E 𝔸ᶠ[E] α))) :=
  (rfl)

/-- The norm phase is multiplicative in the self-adjoint adele. -/
theorem normPhase_add {ι : Type*} [Fintype ι] (α : E)
    (z w : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    normPhase α (z + w) x = normPhase α z x * normPhase α w x := by
  simp only [normPhase_def, Prod.fst_add, Prod.snd_add, Pi.add_apply, AddMemClass.coe_add, add_mul,
    Finset.sum_add_distrib, neg_add, smul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The norm phase of the zero adele is one. -/
@[simp]
theorem normPhase_zero {ι : Type*} [Fintype ι] (α : E)
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    normPhase α 0 x = 1 := by
  simp [normPhase_def]

/-- The norm phase has absolute value one. -/
@[simp]
theorem norm_normPhase {ι : Type*} [Fintype ι] (α : E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    ‖normPhase α z x‖ = 1 := by
  simp [normPhase_def]

/-- For `α ∈ E⁺`, the norm phase is the Gram phase times `ψ(-zα/2)`. -/
theorem normPhase_eq_gramChar_mul {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (α : maximalRealSubfield E) (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (x : (n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) :
    normPhase (α : E) z x =
      gramChar z ((adelicUncurry E n' p).symm x) * selfAdjointAdeleAddChar E (-α) z := by
  rw [gramChar_def, infiniteAdeleAddChar_half_trace_smul_one
      (fun v ↦ infiniteAdeleToComplex_infiniteAdeleOfReals v z.1),
    finiteAdeleAddChar_half_trace_smul_one, selfAdjointAdeleAddChar_apply, normPhase_def,
    adelicUncurry_symm_apply]
  set X := (Function.curry x.1, Function.curry x.2)
  have h₁ (v : InfinitePlace E) :
      ∑ i : n' × p, ‖x.1 i v‖ ^ 2 = ∑ i, ∑ j, ‖X.1 i j v‖ ^ 2 :=
    Fintype.sum_prod_type _
  have h₂ : star x.2 ⬝ᵥ x.2 = ∑ i, ∑ j, star (X.2 i j) * X.2 i j := by
    simp only [dotProduct, Pi.star_apply]
    exact Fintype.sum_prod_type _
  have h₃ : -∑ v, z.1 v * (∑ i, ∑ j, ‖X.1 i j v‖ ^ 2 - (v.embedding (α : E)).re) =
      -∑ v, z.1 v * ∑ i, ∑ j, ‖X.1 i j v‖ ^ 2 +
        -∑ v, z.1 v * (v.embedding ((-α : maximalRealSubfield E) : E)).re := by
    simp only [Subfield.coe_neg, map_neg, Complex.neg_re, mul_sub, Finset.sum_sub_distrib,
      mul_neg, Finset.sum_neg_distrib]
    ring
  have h₄ : (2 : E)⁻¹ • ((z.2 : 𝔸ᶠ[E]) * (∑ i, ∑ j, star (X.2 i j) * X.2 i j -
      algebraMap E 𝔸ᶠ[E] α)) = (2 : E)⁻¹ • ((z.2 : 𝔸ᶠ[E]) * ∑ i, ∑ j, star (X.2 i j) * X.2 i j) +
        algebraMap E 𝔸ᶠ[E] (2⁻¹ * ((-α : maximalRealSubfield E) : E)) * z.2 := by
    simp only [Algebra.smul_def, Subfield.coe_neg, map_mul, map_neg]
    ring
  simp_rw [h₁]
  rw [h₂, h₃, h₄, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  simp only [Circle.coe_mul]
  ring

end TauCeti
