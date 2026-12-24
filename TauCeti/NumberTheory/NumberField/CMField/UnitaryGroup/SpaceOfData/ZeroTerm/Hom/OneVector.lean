/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
public import TauCeti.NumberTheory.NumberField.CMField.AddChar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Lagrangian
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.SplitWeil
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Unipotent
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.Transversal
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.GaussianSlice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors.FundamentalDomain
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.InvertibleTwo
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting.UnipotentInvariance
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Unipotent.Cocompact
import TauCeti.MeasureTheory.Measure.Haar.Basic


/-!
# Zero terms along the line Lagrangians of a hyperbolic plane

Let `E` be a CM field with Weil data `W`, containing a primitive fourth and a primitive seventh root
of unity, and let `P` be a complete splitting of a framed hermitian space `V` into `p` hyperbolic
planes, with isotropic columns `l`, `k`. For `β ∈ E⁺` the span `Λ_β` of the columns of
`l + j⁻¹ β k` is a Lagrangian of `V`, the **line Lagrangian** of `β`; when `p` has one element
these are, with the Lagrangian of `P`, all the Lagrangians of `V`. This file computes the zero
terms along the `Λ_β` of the data twisted by the unipotent radical of `P`, the input of the Fourier
coefficients of the Siegel–Weil formula for one vector
(`ShortGRH/SiegelWeilAndRallisFormulasOnUnitaryGroups` §3.2 (d)).

For a self-adjoint adele `z = (z_∞, z_f) ∈ ℝ^{f} × 𝔸_f⁺`, read as a scalar `p × p` matrix, the
unipotent element `n(0, z)` acts in the model of `P` by the **Gram character**
`X ↦ ψ(½ tr(z X* X))` (`TauCeti.gramChar`), and the twist of `f` at `α ∈ E⁺` is
`ψ(-zα/2) ω(n(0, z), 1) f`, for the split Weil representation `ω`.

## Main definitions

* `TauCeti.gramChar`: the character `X ↦ ψ(½ tr(z X* X))` of adelic `n′ × p` matrices.
* `TauCeti.normPhase`: the phase `x ↦ ψ(z (x* x − α) / 2)` on `𝔸^ι`.
* `Matrix.CompleteSplitting.lineLagrangian`: the line Lagrangian `Λ_β` of `β ∈ E⁺`.
* `Matrix.CompleteSplitting.twist`: the twist `ψ(-zα/2) ω(n(0, z), 1) f`.

## Main results

* `Matrix.CompleteSplitting.lineLagrangian_injective`, `lineLagrangian_val_ne`,
  `eq_lineLagrangian_of_ne`: the line Lagrangians are distinct, differ from the Lagrangian of `P`
  and, for one plane, are all the others.
* `Matrix.CompleteSplitting.mixedValue_splitWeilRep_adelicUnipotent`: `n(0, z)` acts on the values
  `f[X]` by `ψ(½ tr(z X* ε′ X))`.
* `Matrix.CompleteSplitting.zeroTerm_twist`: the zero term along `Λ_β` of the twist of `f` at `z`
  is `∫ f[x] ψ((β + z)(x* x − α)/2) dx`.
* `Matrix.CompleteSplitting.continuous_twist`: the twist is continuous in `z`.
* `Matrix.CompleteSplitting.hasSum_mixedValue_standard`: `θ(f) = ∑_ξ f[ξ]` over the rational
  matrices, for the standard form.
* `Matrix.CompleteSplitting.exists_mixedValue_eq_gaussian`: for `θ ≠ 0`, a datum has the values
  `exp (-∑ ‖x_∞‖²) Φ₀(x_f)`.
* `TauCeti.sum_sum_norm_sq_inv_mul_map_algebraMap`: on a rational vector of norm `α` moved by the
  adelic unitary group of the standard form, the archimedean squared norms add up to
  `∑_v Re Φ_v(α)`.

## Attribution

Adapted from `New.SiegelWeil.siegel_weil_one_vector` and the Fourier coefficient computation of
`integral_gaussian_fourierCoeff_eq_mul_normDensity` in
`src/Lib/SiegelWeil/OneVector/SiegelClassSum.lean` of
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
(commit `bc0e48a9c6`, Apache 2.0, descended from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean), Copyright 2026 Anthropic, PBC). There the
lines and the twist are written for the one-vector case in a product of copies of `ℂ`; here they
are stated for any complete splitting, with adelic matrices.
-/

public section
noncomputable section

open Matrix MeasureTheory NumberField NumberField.IsCMField IsDedekindDomain
open IsDedekindDomain.FiniteAdeleRing
open scoped NumberField.AdeleRing ComplexConjugate
open TauCeti.GlobalNumberFields

namespace TauCeti

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

section Characters

omit [IsCMField E] in
/-- At an infinite place, `⅟2` reads as `2⁻¹`. -/
theorem infiniteAdeleToComplex_invOf_two (v : InfinitePlace E) :
    infiniteAdeleToComplex E v (⅟2 : InfiniteAdeleRing E) = 2⁻¹ := by
  have h := congrArg (infiniteAdeleToComplex E v) (mul_invOf_self (2 : InfiniteAdeleRing E))
  rw [map_mul, map_one, map_ofNat] at h
  exact eq_inv_of_mul_eq_one_right h

omit [IsCMField E] in
/-- `⅟2` in the finite adeles is the image of `2⁻¹ ∈ E`. -/
theorem invOf_two_finiteAdele : (⅟2 : 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] 2⁻¹ := by
  refine invOf_eq_right_inv ?_
  rw [← map_ofNat (algebraMap E 𝔸ᶠ[E]) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]

/-- At an element `β` of `E⁺`, the component at `v` is the real number `Re Φ_v(β)`. -/
theorem infiniteAdeleToComplex_algebraMap_maximalRealSubfield (β : maximalRealSubfield E)
    (v : InfinitePlace E) :
    infiniteAdeleToComplex E v (algebraMap E (InfiniteAdeleRing E) β) =
      ((v.embedding (β : E)).re : ℂ) := by
  rw [infiniteAdeleToComplex_apply, InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]
  have h := IsCMField.complexEmbedding_complexConj (K := E) v.embedding β
  rw [IsCMField.complexConj_apply_eq_self] at h
  exact ((Complex.conj_eq_iff_re).1 h.symm).symm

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
  have hm : ((v.mult : ℕ) : ℝ) = 2 := by
    simp [InfinitePlace.mult]
  have h : infiniteAdeleToComplex E v (⅟2 * (c * ∑ j, ∑ i, star (X i j) * X i j)) =
      ((2⁻¹ * (r v * ∑ j, ∑ i, ‖X i j v‖ ^ 2) : ℝ) : ℂ) := by
    simp only [map_mul, map_sum, infiniteAdeleToComplex_invOf_two, infiniteAdeleToComplex_star,
      Complex.star_def, Complex.conj_mul', hc]
    simp only [infiniteAdeleToComplex_apply,
      (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _)]
    push_cast
    ring
  rw [hm, ← infiniteAdeleToComplex_apply, h, Complex.ofReal_re, Finset.sum_comm]
  ring

/-- **The finite character at a scalar**:
`ψ_f(½ tr(c Xᴴ X)) = ψ_f(2⁻¹ c ∑_{i,j} X*_{ij} X_{ij})`. -/
theorem finiteAdeleAddChar_half_trace_smul_one {n' p : Type*} [Fintype n'] [Fintype p]
    [DecidableEq p] (c : 𝔸ᶠ[E]) (X : Matrix n' p 𝔸ᶠ[E]) :
    finiteAdeleAddChar E (⅟2 * ((c • (1 : Matrix p p _)) * (Xᴴ * X)).trace) =
      finiteAdeleAddChar E ((2 : E)⁻¹ • (c * ∑ i, ∑ j, star (X i j) * X i j)) := by
  rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, invOf_two_finiteAdele,
    Algebra.smul_def]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  rw [Finset.sum_comm (γ := p)]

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
    simp [InfinitePlace.mult]
  rw [hm, ← infiniteAdeleToComplex_apply, map_mul, map_mul, infiniteAdeleToComplex_invOf_two,
    infiniteAdeleToComplex_infiniteAdeleOfReals, infiniteAdeleToComplex_apply,
    InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]
  simp only [Complex.mul_re, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im]
  norm_num
  ring

/-- `z ↦ ψ(zβ/2)` is additive in `β`. -/
theorem selfAdjointAdeleAddChar_add_apply (β β' : maximalRealSubfield E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    selfAdjointAdeleAddChar E (β + β') z =
      selfAdjointAdeleAddChar E β z * selfAdjointAdeleAddChar E β' z := by
  simp only [selfAdjointAdeleAddChar_apply, Subfield.coe_add, map_add, Complex.add_re, mul_add,
    Finset.sum_add_distrib, neg_add, AddChar.map_add_eq_mul, add_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- The **Gram character** `X ↦ ψ(½ tr(z X* X))` of the self-adjoint adele `z`, on adelic
`n′ × p` matrices, with `z` read as a scalar matrix. -/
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

/-- The Gram character is multiplicative in the self-adjoint adele. -/
theorem gramChar_add {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z w : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    gramChar (z + w) X = gramChar z X * gramChar w X := by
  simp only [gramChar_def, Prod.fst_add, Prod.snd_add, map_add, AddMemClass.coe_add, add_smul,
    Matrix.add_mul, trace_add, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The Gram character is one at the zero matrix. -/
@[simp]
theorem gramChar_zero {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    gramChar (n' := n') (p := p) z 0 = 1 := by
  simp [gramChar_def]

/-- **The Gram character at a rational matrix of norm `c`** is `z ↦ ψ(zc/2)`. -/
theorem gramChar_map_algebraMap {n' p : Type*} [Fintype n'] [Fintype p] [DecidableEq p]
    [Unique p] (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) (ξ : Matrix n' p E)
    {c : maximalRealSubfield E} (hc : (ξᴴ * ξ) default default = (c : E)) :
    gramChar z (ξ.map (algebraMap E (InfiniteAdeleRing E)), ξ.map (algebraMap E 𝔸ᶠ[E])) =
      selfAdjointAdeleAddChar E c z := by
  have hξ : ξᴴ * ξ = (c : E) • (1 : Matrix p p E) := by
    ext i j
    rw [Subsingleton.elim i default, Subsingleton.elim j default, hc]
    simp
  have h_map (R : Type) [CommRing R] [StarRing R] [Algebra E R] [StarModule E R]
      (hR : ∀ a : E, algebraMap E R (star a) = star (algebraMap E R a)) :
      (ξ.map (algebraMap E R))ᴴ * ξ.map (algebraMap E R) = algebraMap E R c • 1 := by
    rw [← conjTranspose_map _ hR, ← Matrix.map_mul, hξ]
    ext i j
    by_cases h : i = j <;> simp [h]
  have htr {R : Type} [CommRing R] (a b : R) :
      ((a • (1 : Matrix p p R)) * (b • 1)).trace = a * b := by
    simp [Matrix.trace, Finset.univ_unique, mul_comm]
  rw [gramChar_def, h_map _ algebraMap_star_comm, h_map _ algebraMap_star_comm,
    htr, htr, infiniteAdeleAddChar_half_infiniteAdeleOfReals_mul_algebraMap,
    selfAdjointAdeleAddChar_apply, invOf_two_finiteAdele]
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

/-- The norm phase is the Gram character times `ψ(-zα/2)`. -/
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

end Characters

section UnitaryGroup

variable {n' p : Type*} [Fintype n'] [DecidableEq n']

/-- **The adelic unitary group of the standard definite form preserves `X* X`**, in both
components. -/
theorem conjTranspose_inv_mul_inv_mul (h : adelicUnitaryGroup E (1 : n' → ℤˣ))
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) : Matrix n' n' _) *
          X.1)ᴴ * ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
            Matrix n' n' _) * X.1) = X.1ᴴ * X.1 ∧
      ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) *
          X.2)ᴴ * ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) :
            Matrix n' n' _) * X.2) = X.2ᴴ * X.2 := by
  have h₁ : ((h⁻¹ : adelicUnitaryGroup E (1 : n' → ℤˣ)) :
      GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1 ∈ infiniteAdelicUnitaryGroup E 1 :=
    (h⁻¹).property.1
  have h₂ : ((h⁻¹ : adelicUnitaryGroup E (1 : n' → ℤˣ)) :
      GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2 ∈ finiteAdelicUnitaryGroup E n' :=
    (h⁻¹).property.2
  rw [mem_unitaryGroupOf_iff] at h₁
  rw [mem_unitarySubgroup_iff] at h₂
  have h₂' := congrArg (fun g : GL n' 𝔸ᶠ[E] ↦ (g : Matrix n' n' 𝔸ᶠ[E]))
    (Unitary.star_mul_self_of_mem h₂)
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one] at h₁
  simp only [Units.val_mul, Units.val_one] at h₂'
  constructor
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ X.1, ← star_eq_conjTranspose]
    simpa [Subgroup.coe_inv, Prod.fst_inv] using
      congrArg (fun M ↦ X.1ᴴ * (M * X.1)) h₁
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ X.2, ← star_eq_conjTranspose]
    simpa [Subgroup.coe_inv, Prod.snd_inv] using
      congrArg (fun M ↦ X.2ᴴ * (M * X.2)) h₂'

/-- The Gram character is unchanged by the adelic unitary group of the standard form. -/
theorem gramChar_inv_mul [Fintype p] [DecidableEq p]
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) (h : adelicUnitaryGroup E (1 : n' → ℤˣ))
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    gramChar z ((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
        Matrix n' n' _) * X.1,
      (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).2⁻¹ : GL n' _) : Matrix n' n' _) * X.2) =
      gramChar z X := by
  obtain ⟨h₁, h₂⟩ := conjTranspose_inv_mul_inv_mul h X
  simp only [gramChar_def, h₁, h₂]

/-- On a rational vector of norm `α`, moved by the adelic unitary group of the standard form, the
archimedean squared norms add up to `∑_v Re Φ_v(α)`. -/
theorem sum_sum_norm_sq_inv_mul_map_algebraMap [Fintype p] [DecidableEq p] [Unique p]
    (h : adelicUnitaryGroup E (1 : n' → ℤˣ)) (ξ : Matrix n' p E) {α : E}
    (hξ : ξᴴ * ξ = α • (1 : Matrix p p E)) :
    ∑ i : n' × p, ∑ v, ‖((((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
        Matrix n' n' _) * ξ.map (algebraMap E (InfiniteAdeleRing E)) :
          Matrix n' p (InfiniteAdeleRing E)) i.1 i.2 v‖ ^ 2 =
      ∑ v : InfinitePlace E, (v.embedding α).re := by
  set X := (((h : GL n' (InfiniteAdeleRing E) × GL n' 𝔸ᶠ[E]).1⁻¹ : GL n' _) :
    Matrix n' n' _) * ξ.map (algebraMap E (InfiniteAdeleRing E))
  have h₂ : (ξ.map (algebraMap E (InfiniteAdeleRing E)))ᴴ * ξ.map (algebraMap E _) =
      algebraMap E (InfiniteAdeleRing E) α • (1 : Matrix p p _) := by
    rw [← conjTranspose_map _ algebraMap_star_comm, ← Matrix.map_mul, hξ]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hX : Xᴴ * X = algebraMap E (InfiniteAdeleRing E) α • (1 : Matrix p p _) :=
    ((conjTranspose_inv_mul_inv_mul h
      (ξ.map (algebraMap E _), ξ.map (algebraMap E 𝔸ᶠ[E]))).1).trans h₂
  have hv (v : InfinitePlace E) : ∑ i, ‖X i default v‖ ^ 2 = (v.embedding α).re := by
    have := congrArg (fun M ↦ (infiniteAdeleToComplex E v (M default default)).re) hX
    simp only [Matrix.mul_apply, conjTranspose_apply, map_sum, map_mul,
      infiniteAdeleToComplex_star, Complex.star_def, Matrix.smul_apply, one_apply_eq,
      smul_eq_mul, mul_one] at this
    rw [infiniteAdeleToComplex_apply, InfiniteAdeleRing.extensionEmbedding_algebraMap_apply]
      at this
    rw [← this, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.conj_mul', infiniteAdeleToComplex_apply,
      InfinitePlace.Completion.norm_extensionEmbedding]
    norm_cast
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ hv v

end UnitaryGroup

end TauCeti

namespace Matrix.CompleteSplitting

open TauCeti TauCeti.ReproducingModel TauCeti.WeilData TauCeti.FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type} {n' p : Type*}
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {V : FramedHermitianSpace E s} (P : CompleteSplitting V.gram p)
  {Φ : CMType E} (W : WeilData Φ)

section Lines

/-- **The line `Λ_β`**: for `β ∈ E⁺`, the span of the columns of `l + j⁻¹ β k` is a Lagrangian. -/
theorem isLagrangian_range_l_add_inv_j_mul_smul_k (β : maximalRealSubfield E) :
    V.gram.IsLagrangian (LinearMap.range (P.l + (W.j⁻¹ * (β : E)) • P.k).mulVecLin) := by
  refine P.isLagrangian_range_l_add_smul_k ?_
  rw [star_mul', star_inv₀, W.star_j, star_eq_complexConj (β : E), complexConj_apply_eq_self,
    inv_neg, neg_mul]

/-- The **line Lagrangians** `Λ_β = span(l + j⁻¹ β k)` for `β ∈ E⁺`, as points of the type of
Lagrangians of `V`. -/
def lineLagrangian (β : maximalRealSubfield E) :
    {L : Submodule E (n → E) // V.gram.IsLagrangian L} :=
  ⟨_, P.isLagrangian_range_l_add_inv_j_mul_smul_k W β⟩

/-- The line Lagrangian `Λ_β` is the span of the columns of `l + j⁻¹ β k`. -/
theorem lineLagrangian_val (β : maximalRealSubfield E) :
    (P.lineLagrangian W β).val = LinearMap.range (P.l + (W.j⁻¹ * (β : E)) • P.k).mulVecLin :=
  (rfl)

/-- Distinct `β` give distinct line Lagrangians. -/
theorem lineLagrangian_injective [Nonempty p] : Function.Injective (P.lineLagrangian W) := by
  intro β β' h
  have h' := CompleteSplitting.range_l_add_smul_k_inj.1 (congrArg Subtype.val h)
  exact Subtype.ext (mul_left_cancel₀ (inv_ne_zero W.j_ne_zero) h')

/-- No line Lagrangian is the Lagrangian of `P`. -/
theorem lineLagrangian_val_ne [Nonempty p] (β : maximalRealSubfield E) :
    (P.lineLagrangian W β).val ≠ P.lagrangian := by
  intro h
  have h_disj : Disjoint (P.lineLagrangian W β).val (P.lineLagrangian W β).val := by
    have := P.disjoint_range_l_add_k_mul_lagrangian ((W.j⁻¹ * (β : E)) • (1 : Matrix p p E))
    rw [Matrix.mul_smul, Matrix.mul_one] at this
    nth_rewrite 2 [h]
    exact this
  obtain ⟨i⟩ := ‹Nonempty p›
  have hv : (P.l + (W.j⁻¹ * (β : E)) • P.k) *ᵥ Pi.single i 1 ∈
      (P.lineLagrangian W β).val := LinearMap.mem_range_self _ _
  rw [disjoint_self.1 h_disj, Submodule.mem_bot] at hv
  have := congrArg (P.lCoord *ᵥ ·) hv
  rw [mulVec_mulVec, Matrix.mul_add, Matrix.mul_smul, P.lCoord_mul_l, P.lCoord_mul_k, smul_zero,
    add_zero, one_mulVec] at this
  simp at this

/-- Every Lagrangian of `V` other than the Lagrangian of `P` is a line Lagrangian, when `p` has
one element. -/
theorem eq_lineLagrangian_of_ne [Unique p] {L : {L : Submodule E (n → E) // V.gram.IsLagrangian L}}
    (hL : L.val ≠ P.lagrangian) : ∃ β, P.lineLagrangian W β = L := by
  rcases P.eq_lagrangian_or_exists_range_l_add_smul_k_eq W.star_j W.j_ne_zero L.property with
    h | ⟨β, hβ, h⟩
  · exact (hL h).elim
  · exact ⟨⟨β, (complexConj_eq_self_iff (K := E) β).1 (by rw [← star_eq_complexConj, hβ])⟩,
      Subtype.ext h⟩

end Lines

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (μ : Measure (((n' × p → InfiniteAdeleRing E) × (n' × p → 𝔸ᶠ[E])) ⧸
    (FramedHermitianSpace.standard E (n' × p)).rationalVectors.range)) [μ.IsAddRightInvariant]

section Unipotent

variable {s' : n' → ℤˣ} (T : FramedHermitianSpace E s')
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ} (hθ : IsLatticeInvariant (V.hom T).rationalVectors θ)

include hθ in
/-- **The unipotent radical acts in the model of a complete splitting by a character**:
`(ω(n(0, z), 1) f)[X] = ψ(½ tr(z X* ε′ X)) f[X]`, where `ω` is the split Weil representation,
`ε′` the signs of `T` and `f[X]` the value `Matrix.CompleteSplitting.mixedValue` at `X`. -/
theorem mixedValue_splitWeilRep_adelicUnipotent
    (z : Matrix p p (InfiniteAdeleRing E) × Matrix p p 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E])
    (f : W.spaceOfData (pairSigns s' s)) :
    P.mixedValue T W μ θ X (W.splitWeilRep s s' h₄ h₇
        ((P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j
          0 z, 1) f) =
      ((infiniteAdeleAddChar E (⅟2 * (z.1 * (X.1ᴴ *
          diagonal (fun i ↦ ((s' i : ℤ) : InfiniteAdeleRing E)) * X.1)).trace) : ℂ) *
        (finiteAdeleAddChar E (⅟2 * (z.2 * (X.2ᴴ * X.2)).trace) : ℂ)) *
        P.mixedValue T W μ θ X f := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom T).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    splitWeilRep_def, (P.copy rfl gram_standard).homSlice_pairWeilRep_adelicUnipotent T W μ hθ
      (isThetaFunctional_evalCLM_zero ν₀) h₄ h₇ _ 1 0 z X f, map_smul, smul_eq_mul]
  congr 2
  rw [Subsingleton.elim (adelicUncurry E n' Empty _) 0]
  exact HeisenbergDatum.Representation.zero_apply _ _

end Unipotent

section Twist

variable {θ : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom (FramedHermitianSpace.standard E n')).rationalVectors θ)

/-- The **twist** `ψ(-zα/2) ω(n(0, z), 1) f` of a datum `f` by the unipotent element of the
self-adjoint adele `z`, read as a scalar matrix, where `ω` is the split Weil representation. -/
def twist (α : maximalRealSubfield E) (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s))
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) :=
  (selfAdjointAdeleAddChar E (-α) z : ℂ) • W.splitWeilRep s 1 h₄ h₇
    ((P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j 0
      (infiniteAdeleOfReals E z.1 • (1 : Matrix p p _), (z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p _)), 1) f

/-- The defining formula of `Matrix.CompleteSplitting.twist`. -/
theorem twist_def (α : maximalRealSubfield E) (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s))
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    P.twist W h₄ h₇ α f z = (selfAdjointAdeleAddChar E (-α) z : ℂ) • W.splitWeilRep s 1 h₄ h₇
      ((P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j 0
        (infiniteAdeleOfReals E z.1 • (1 : Matrix p p _), (z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p _)),
          1) f :=
  (rfl)

include hθ in
/-- The values of the twist: `(twist f z)[X] = ψ(-zα/2) ψ(½ tr(z X* X)) f[X]`. -/
theorem mixedValue_twist (α : maximalRealSubfield E)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s))
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E])
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    P.mixedValue (FramedHermitianSpace.standard E n') W μ θ X (P.twist W h₄ h₇ α f z) =
      selfAdjointAdeleAddChar E (-α) z * gramChar z X *
        P.mixedValue (FramedHermitianSpace.standard E n') W μ θ X f := by
  rw [twist_def, map_smul, P.mixedValue_splitWeilRep_adelicUnipotent W h₄ h₇ μ _ hθ,
    smul_eq_mul]
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one,
    gramChar_def]
  ring

/-- The phase of `n(0, β)` along a transversal is the Gram character at the image of `β ∈ E⁺`. -/
theorem unipotentSlicePhase_smul_one (β : maximalRealSubfield E)
    (X : Matrix n' p (InfiniteAdeleRing E) × Matrix n' p 𝔸ᶠ[E]) :
    IsotropicSplitting.unipotentSlicePhase (1 : n' → ℤˣ) ((β : E) • (1 : Matrix p p E)) X =
      gramChar (selfAdjointAdeleEmbedding E β) X := by
  have h₁ : ((β : E) • (1 : Matrix p p E)).map (algebraMap E (InfiniteAdeleRing E)) =
      algebraMap E (InfiniteAdeleRing E) β • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have h₂ : ((β : E) • (1 : Matrix p p E)).map (algebraMap E 𝔸ᶠ[E]) =
      algebraMap E 𝔸ᶠ[E] β • 1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [IsotropicSplitting.unipotentSlicePhase_def, gramChar_def]
  simp only [Pi.one_apply, Units.val_one, Int.cast_one, diagonal_one, Matrix.mul_one]
  rw [h₁, h₂, coe_selfAdjointAdeleEmbedding_snd,
    infiniteAdeleAddChar_half_trace_smul_one
      (infiniteAdeleToComplex_algebraMap_maximalRealSubfield β),
    infiniteAdeleAddChar_half_trace_smul_one (fun v ↦
      (infiniteAdeleToComplex_infiniteAdeleOfReals v _).trans (by
        rw [selfAdjointAdeleEmbedding_fst]))]

open Classical in
include hθ in
/-- **The zero terms of the twist**: along the line Lagrangian `Λ_β` of `β ∈ E⁺`, the zero term of
the twist of `f` at `z` is `∫ f[x] ψ((β + z)(x* x − α)/2) dx`, for the Haar measure of `𝔸^{n′ × p}`
in which the rational vectors have covolume one. -/
theorem zeroTerm_twist [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure] (α : maximalRealSubfield E)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) (β : maximalRealSubfield E)
    (z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E]) :
    (P.lineLagrangian W β).property.zeroTerm (FramedHermitianSpace.standard E n') W θ
        (P.twist W h₄ h₇ α f z) =
      ∫ x, P.mixedValue (FramedHermitianSpace.standard E n') W μ θ
          ((adelicUncurry E n' p).symm x) f *
        normPhase (α : E) (selfAdjointAdeleEmbedding E β + z) x
        ∂(Measure.pi fun _ : n' × p ↦
          volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
            (Measure.pi fun _ : n' × p ↦ standardFiniteAdeleHaar E) := by
  set ν := (Measure.pi fun _ : n' × p ↦
    volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).prod
      (Measure.pi fun _ : n' × p ↦ standardFiniteAdeleHaar E)
  have : (volume.map (InfiniteAdeleRing.ringEquiv_mixedSpace E).symm).IsAddHaarMeasure :=
    InfiniteAdeleRing.isAddHaarMeasure_map_ringEquiv_mixedSpace_symm E
  have : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hF := isAddFundamentalDomain_frameCoords_preimage_pi_adeleFundamentalDomain
    (FramedHermitianSpace.standard E (n' × p)) ν
  have hν : ν.real ((FramedHermitianSpace.standard E (n' × p)).frameCoords ⁻¹'
      Set.univ.pi fun _ ↦ adeleFundamentalDomain E) = 1 := by
    rw [measureReal_def, measure_frameCoords_preimage_pi_adeleFundamentalDomain_eq_one,
      ENNReal.toReal_one]
  have hLb : LinearMap.range (P.l + P.k * (W.j⁻¹ • ((β : E) • (1 : Matrix p p E)))).mulVecLin =
      (P.lineLagrangian W β).val := by
    rw [smul_smul, Matrix.mul_smul, Matrix.mul_one, lineLagrangian_val]
  have h := Matrix.IsLagrangian.measureReal_smul_zeroTerm_eq_integral_of_range_l_add_k_mul_eq
    (FramedHermitianSpace.standard E n') W μ hθ h₄ h₇ P (P.lineLagrangian W β).property ν hLb hF
    (P.twist W h₄ h₇ α f z)
  rw [hν, one_smul] at h
  rw [h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, P.mixedValue_twist W h₄ h₇ μ hθ, unipotentSlicePhase_smul_one, normPhase_eq,
    gramChar_add, AddChar.map_add_eq_mul, Circle.coe_mul,
    selfAdjointAdeleAddChar_selfAdjointAdeleEmbedding, Circle.coe_one]
  ring

/-- The twist is continuous in the self-adjoint adele. -/
theorem continuous_twist (α : maximalRealSubfield E)
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) : Continuous (P.twist W h₄ h₇ α f) := by
  have h₁ : Continuous fun z : (InfinitePlace E → ℝ) × selfAdjoint 𝔸ᶠ[E] ↦
      (P.copy rfl gram_standard).adelicUnipotent (j := Units.mk0 W.j W.j_ne_zero) W.star_j 0
        (infiniteAdeleOfReals E z.1 • (1 : Matrix p p (InfiniteAdeleRing E)),
          (z.2 : 𝔸ᶠ[E]) • (1 : Matrix p p 𝔸ᶠ[E])) :=
    ((P.copy rfl gram_standard).continuous_adelicUnipotent W.star_j).comp
      (continuous_const.prodMk (((continuous_infiniteAdeleOfReals.comp continuous_fst).smul
        continuous_const).prodMk ((continuous_subtypeVal.comp continuous_snd).smul
          continuous_const)))
  exact (continuous_selfAdjointAdeleAddChar (-α)).smul
    (((W.splitWeilRep s 1 h₄ h₇).continuous_orbit f).comp (h₁.prodMk continuous_const))

end Twist

section Gaussian

variable {θ : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) →L[ℂ] ℂ}
  (hθ : IsLatticeInvariant (V.hom (FramedHermitianSpace.standard E n')).rationalVectors θ)

include hθ h₄ h₇ in
/-- **The theta functional is the sum of the values at the rational matrices**, for the standard
form: `θ(f) = ∑_{ξ ∈ E^{n′ × p}} f[ξ]`. -/
theorem hasSum_mixedValue_standard [IsProbabilityMeasure μ]
    (f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s)) :
    HasSum (fun ξ : Matrix n' p E ↦ P.mixedValue (FramedHermitianSpace.standard E n') W μ θ
      (ξ.map (algebraMap E _), ξ.map (algebraMap E _)) f) (θ f) := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom
      (FramedHermitianSpace.standard E n')).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  simpa [mixedValue_def, frame_standard] using
    (P.copy rfl gram_standard).hasSum_apply_homSlice (FramedHermitianSpace.standard E n') W μ hθ
      h₄ h₇ (isThetaFunctional_evalCLM_zero ν₀) f

include hθ h₄ h₇ in
/-- **A datum with Gaussian values**: for `θ ≠ 0` and a Schwartz–Bruhat function `Φ₀` on
`𝔸_f^{n′ × p}`, some datum has the values `f[x] = exp (-∑ ‖x_∞‖²) Φ₀(x_f)` in the model of `P`. -/
theorem exists_mixedValue_eq_gaussian [IsProbabilityMeasure μ] (h_ne : θ ≠ 0)
    {Φ₀ : (n' × p → 𝔸ᶠ[E]) → ℂ} (hΦ₀ : IsSchwartzBruhatAbove Set.univ Φ₀) :
    ∃ f : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s), ∀ x,
      P.mixedValue (FramedHermitianSpace.standard E n') W μ θ ((adelicUncurry E n' p).symm x) f =
        Real.exp (-∑ i, ∑ v, ‖x.1 i v‖ ^ 2) * Φ₀ x.2 := by
  let ν₀ : Measure (((n' × Empty → InfiniteAdeleRing E) × (n' × Empty → 𝔸ᶠ[E])) ⧸
    ((FramedHermitianSpace.standard E Empty).hom
      (FramedHermitianSpace.standard E n')).rationalVectors.range) :=
      Measure.addHaarMeasure ⊤
  have : IsProbabilityMeasure ν₀ := Measure.isProbabilityMeasure_addHaarMeasure_top
  obtain ⟨f, hf⟩ := IsotropicSplitting.exists_slice_eq_smul_dataVacuum
    ((P.copy rfl gram_standard).homSource (FramedHermitianSpace.standard E n')) W μ hθ h₄ h₇
    (isThetaFunctional_evalCLM_zero ν₀) h_ne hΦ₀
  refine ⟨f, fun x ↦ ?_⟩
  rw [mixedValue_def, ContinuousLinearMap.comp_apply, IsotropicSplitting.homSlice_def]
  simp only [frame_standard, Prod.fst_one, Prod.snd_one, Units.val_one, Matrix.one_mul,
    Prod.mk.eta]
  rw [(adelicUncurry E n' p).apply_symm_apply, hf, map_smul, smul_eq_mul, evalCLM_apply,
    WeilData.dataVacuum_apply_zero, mul_one]

end Gaussian

end Matrix.CompleteSplitting
