/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec.Uncurry

/-!
# The Gram phase and the norm phase of a self-adjoint adele

Let `E` be a CM field with additive character `ψ` of its adeles. A self-adjoint adele
`z = (z_∞, z_f) ∈ ℝ^{∞} × 𝔸_f⁺`, read as a scalar `p × p` matrix, gives the **Gram phase**
`X ↦ ψ(½ tr(z X* X))` on adelic `n′ × p` matrices (`TauCeti.gramChar`). It is quadratic in `X`,
and for fixed `X` an additive character of `z`. Similarly `α ∈ E` gives the **norm phase**
`x ↦ ψ(z (x* x − α) / 2)` on adelic vectors (`TauCeti.normPhase`). Both are phases of the
unipotent radical of a complete splitting acting on the Weil representation.

## Main definitions

* `TauCeti.gramChar`: the phase `X ↦ ψ(½ tr(z X* X))` of adelic `n′ × p` matrices.
* `TauCeti.normPhase`: the phase `x ↦ ψ(z (x* x − α) / 2)` on `𝔸^ι`.

## Main results

* `TauCeti.infiniteAdeleAddChar_half_trace_smul_one`,
  `TauCeti.finiteAdeleAddChar_half_trace_smul_one`: the archimedean and finite characters at
  `½ tr(c X* X)` for a scalar `c`.
* `TauCeti.infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap`: for a totally complex
  field, `ψ_∞(½ r c) = 𝐞(-∑_v r_v Re Φ_v(c))`.
* `TauCeti.gramChar_add`, `TauCeti.gramChar_zero_left`: the Gram phase is a character of `z`.
* `TauCeti.gramChar_map_algebraMap`: at a rational matrix `ξ` with `tr(ξ* ξ) = c ∈ E⁺`, the Gram
  phase is `z ↦ ψ(zc/2)`.
* `TauCeti.normPhase_eq`: the norm phase is the Gram phase times `ψ(-zα/2)`.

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

section TotallyComplex

variable {E : Type*} [Field E] [NumberField E] [IsTotallyComplex E]

/-- `ψ_∞(½ r c) = 𝐞(-∑_v r_v Re Φ_v(c))` for real components `r` and `c ∈ E`. -/
theorem infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap
    (r : InfinitePlace E → ℝ) (c : E) :
    infiniteAdeleAddChar E
        (⅟2 * (infiniteAdeleOfReals E r * algebraMap E (InfiniteAdeleRing E) c)) =
      Real.fourierChar (-∑ v, r v * (v.embedding c).re) := by
  rw [infiniteAdeleAddChar_apply, infiniteAdeleTrace_apply]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hm : ((v.mult : ℕ) : ℝ) = 2 := by
    rw [IsTotallyComplex.mult_eq, Nat.cast_ofNat]
  rw [hm, ← infiniteAdeleToComplex_apply, map_mul, map_mul,
    infiniteAdeleToComplex_invOf_two, infiniteAdeleToComplex_infiniteAdeleOfReals,
    infiniteAdeleToComplex_apply, InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]
  simp only [Complex.mul_re, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

end TotallyComplex

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **The archimedean character at a real scalar**: for an infinite adele `c` with real
components `r_v` and an adelic `n′ × p` matrix `X`,
`ψ_∞(½ tr(c Xᴴ X)) = 𝐞(-∑_v r_v ∑_{i,j} ‖X_{ij,v}‖²)`. -/
theorem infiniteAdeleAddChar_half_trace_smul_one {n' p : Type*} [Fintype n'] [Fintype p]
    [DecidableEq p] {c : InfiniteAdeleRing E} {r : InfinitePlace E → ℝ}
    (hc : ∀ v, infiniteAdeleToComplex E v c = r v) (X : Matrix n' p (InfiniteAdeleRing E)) :
    infiniteAdeleAddChar E (⅟2 * ((c • (1 : Matrix p p _)) * (Xᴴ * X)).trace) =
      Real.fourierChar (-∑ v, r v * ∑ i, ∑ j, ‖X i j v‖ ^ 2) := by
  have hM : ((c • (1 : Matrix p p _)) * (Xᴴ * X)).trace =
      c * ∑ j, ∑ i, star (X i j) * X i j := by
    rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [infiniteAdeleAddChar_apply, infiniteAdeleTrace_apply, hM]
  congr 2
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h : infiniteAdeleToComplex E v (⅟2 * (c * ∑ j, ∑ i, star (X i j) * X i j)) =
      ((2⁻¹ * (r v * ∑ j, ∑ i, ‖X i j v‖ ^ 2) : ℝ) : ℂ) := by
    simp only [map_mul, map_sum, infiniteAdeleToComplex_invOf_two, infiniteAdeleToComplex_star,
      Complex.star_def, Complex.conj_mul', hc]
    simp only [infiniteAdeleToComplex_apply,
      (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]
    push_cast
    ring
  have hm : ((v.mult : ℕ) : ℝ) = 2 := by
    rw [IsTotallyComplex.mult_eq, Nat.cast_ofNat]
  rw [hm, ← infiniteAdeleToComplex_apply, h, Complex.ofReal_re, Finset.sum_comm]
  ring

/-- **The finite character at a scalar**:
`ψ_f(½ tr(c Xᴴ X)) = ψ_f(2⁻¹ c ∑_{i,j} X*_{ij} X_{ij})`. -/
theorem finiteAdeleAddChar_half_trace_smul_one {n' p : Type*} [Fintype n'] [Fintype p]
    [DecidableEq p] (c : 𝔸ᶠ[E]) (X : Matrix n' p 𝔸ᶠ[E]) :
    finiteAdeleAddChar E (⅟2 * ((c • (1 : Matrix p p _)) * (Xᴴ * X)).trace) =
      finiteAdeleAddChar E ((2 : E)⁻¹ • (c * ∑ i, ∑ j, star (X i j) * X i j)) := by
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
    FiniteAdeleRing.invOf_two_eq_algebraMap, invOf_eq_inv, Algebra.smul_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm (γ := p)]

/-- Along an algebra map compatible with the conjugations, the trace of the Gram matrix of a
rational matrix is the image of the trace of its Gram matrix. -/
theorem trace_conjTranspose_map_mul_map {n' p : Type*} [Fintype n'] [Fintype p] {R : Type*}
    [CommRing R] [StarRing R] [Algebra E R] [StarModule E R] (ξ : Matrix n' p E) :
    ((ξ.map (algebraMap E R))ᴴ * ξ.map (algebraMap E R)).trace =
      algebraMap E R (ξᴴ * ξ).trace := by
  rw [← conjTranspose_map _ algebraMap_star_comm, ← Matrix.map_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]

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

/-- **The Gram phase at a rational matrix with Gram trace `c`** is `z ↦ ψ(zc/2)`. -/
theorem gramChar_map_algebraMap {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) (ξ : Matrix n' p E)
    {c : maximalRealSubfield E} (hc : (ξᴴ * ξ).trace = (c : E)) :
    gramChar z (ξ.map (algebraMap E (InfiniteAdeleRing E)), ξ.map (algebraMap E 𝔸ᶠ[E])) =
      selfAdjointAdeleAddChar E c z := by
  rw [gramChar_def, Matrix.smul_mul, Matrix.one_mul, trace_smul, Matrix.smul_mul, Matrix.one_mul,
    trace_smul, trace_conjTranspose_map_mul_map, trace_conjTranspose_map_mul_map, hc,
    smul_eq_mul, smul_eq_mul, infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap,
    selfAdjointAdeleAddChar_apply, FiniteAdeleRing.invOf_two_eq_algebraMap, invOf_eq_inv]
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

/-- The norm phase of the zero adele is one. -/
@[simp]
theorem normPhase_zero {ι : Type*} [Fintype ι] (α : E)
    (x : (ι → InfiniteAdeleRing E) × (ι → 𝔸ᶠ[E])) :
    normPhase α 0 x = 1 := by
  simp [normPhase_def]

/-- The norm phase is the Gram phase times `ψ(-zα/2)`. -/
theorem normPhase_eq {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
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
