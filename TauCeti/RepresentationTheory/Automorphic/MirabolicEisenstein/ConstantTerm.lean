/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient
public import TauCeti.NumberTheory.NumberField.Global.Adeles.CompactQuotient.Matrix
public import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Continuation
public import TauCeti.RepresentationTheory.Automorphic.MirabolicEisenstein.Unfolding
import Mathlib.LinearAlgebra.Matrix.Unique
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Unipotent
import TauCeti.MeasureTheory.Measure.Haar.Quotient.Fubini
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.SchwartzBruhat.Partial
import TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.Theta.ConstantTerm
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Determinant

/-!
# Constant terms of mirabolic Eisenstein series

Let `K` be a number field with adele ring `𝔸`, let `Φ` be a Schwartz–Bruhat function on `𝔸^n` and
`η` a Hecke character. The mirabolic Eisenstein series `E(g, s; Φ, η)` continues to all `s`
(`TauCeti.GlobalNumberFields.mirabolicEisensteinContinuation`). This file computes its constant
terms, the means of `E(n g, s)` over `N(K) \ N(𝔸)`, along the unipotent radicals `N` of the standard
maximal parabolic subgroups of `GL_n`. For continuous functions these means are the constant terms
`Subgroup.constantTerm`, by
`TauCeti.GlobalNumberFields.constantTerm_unitriangularSubgroup_eq_quotientMean`.

Splitting the rows into two blocks, `α` and `β`, the group `N` consists of the matrices
`n(X) = (1 X; 0 1)` with `X ∈ M_{α × β}`. The constant term is a sum of two terms. The first is
`|det g| ^ s Λ(y ↦ Φ ((0, y) g), η ‖·‖ ^ (n s))`, with `Λ` the continued Mellin transform of a theta
function on `𝔸^β`; it only involves the rows of `g` in `β`. The second has the same shape, for the
rows in `α` of the inverse transpose of `g`, the Fourier transform of `Φ`, the character `η⁻¹` and
`1 - s`. For `GL₂` both blocks consist of one row, and both terms continue mirabolic sections, the
functions whose sums over `P(K) \ GL₂(K)` are mirabolic Eisenstein series.

## Main definitions

* `TauCeti.GlobalNumberFields.mirabolicEisensteinRows`: the term attached to a family of rows.

## Main results

* `TauCeti.GlobalNumberFields.mirabolicEisensteinRows_eq_mirabolicSection`: for a single row, in the
  half-plane of convergence, this term is the mirabolic section at that row.
* `quotientMean_mirabolicEisensteinContinuation_reindexGL_upperBlockGL_mul`: the constant terms
  along maximal parabolic subgroups.
* `quotientMean_mirabolicEisensteinContinuation_upperRightHom_mul`: the constant term for `GL₂`.

## References

* H. Jacquet, R. P. Langlands, *Automorphic forms on GL(2)*, Lecture Notes in Mathematics 114, 1970.
* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), §4.
* D. Bump, *Automorphic forms and representations*, Cambridge University Press, 1997, §3.7.
-/

public section

noncomputable section

open Matrix MeasureTheory NumberField
open scoped NumberField.AdeleRing NNReal MatrixGroups

namespace TauCeti.GlobalNumberFields

open HeckeCharacter

variable {K : Type*} [Field K] [NumberField K] {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [Fintype β]

section Rows

variable [MeasurableSpace (IdeleClassGroup (𝓞 K) K)]

/-- The term attached to a family `r : α → ι` of rows in the constant terms of a mirabolic
Eisenstein series: `|det g| ^ s Λ(y ↦ Φ (y g_r), η ‖·‖ ^ (n s))`, where `n = #ι`, where `g_r` is the
matrix with rows `g_{r a}`, `a : α`, and `Λ` is the continued Mellin transform of the theta function
on `𝔸^α`. For `r = id` this is the continued Eisenstein series itself
(`TauCeti.GlobalNumberFields.mirabolicEisensteinRows_id`), and for a single row it continues the
mirabolic section at that row
(`TauCeti.GlobalNumberFields.mirabolicEisensteinRows_eq_mirabolicSection`). -/
def mirabolicEisensteinRows (ν : Measure (IdeleClassGroup (𝓞 K) K)) (η : HeckeCharacter K)
    (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (r : α → ι) (g : GL ι 𝔸[K]) : ℂ :=
  (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
    adelePiThetaMellin ν (fun y : α → 𝔸[K] ↦ Φ (y ᵥ* (g : Matrix ι ι 𝔸[K]).submatrix r id))
      (η * normPow K (Fintype.card ι * s))

/-- The formula defining `mirabolicEisensteinRows`. -/
theorem mirabolicEisensteinRows_def (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (r : α → ι) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinRows ν η Φ s r g =
      (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s *
        adelePiThetaMellin ν (fun y : α → 𝔸[K] ↦ Φ (y ᵥ* (g : Matrix ι ι 𝔸[K]).submatrix r id))
          (η * normPow K (Fintype.card ι * s)) :=
  (rfl)

/-- The term attached to all the rows is the continued Eisenstein series. -/
@[simp]
theorem mirabolicEisensteinRows_id (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) :
    mirabolicEisensteinRows ν η Φ s id = mirabolicEisensteinContinuation ν η Φ s := by
  ext g
  rw [mirabolicEisensteinRows_def, mirabolicEisensteinContinuation_def, submatrix_id_id]

/-- The term attached to a family of rows vanishes for `Φ = 0`. -/
@[simp]
theorem mirabolicEisensteinRows_zero (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (s : ℂ) (r : α → ι) :
    mirabolicEisensteinRows ν η (0 : (ι → 𝔸[K]) → ℂ) s r = 0 := by
  ext g
  simp [mirabolicEisensteinRows_def]

/-- The term attached to a family of rows is homogeneous in `Φ`. -/
theorem mirabolicEisensteinRows_const_mul (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (r : α → ι) (c : ℂ) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinRows ν η (fun x ↦ c * Φ x) s r g =
      c * mirabolicEisensteinRows ν η Φ s r g := by
  rw [mirabolicEisensteinRows_def, adelePiThetaMellin_const_mul ν c fun y : α → 𝔸[K] ↦
    Φ (y ᵥ* (g : Matrix ι ι 𝔸[K]).submatrix r id), mul_left_comm, ← mirabolicEisensteinRows_def]

/-- The term attached to a family of rows does not depend on the labelling of the family. -/
theorem mirabolicEisensteinRows_comp_equiv (ν : Measure (IdeleClassGroup (𝓞 K) K))
    (η : HeckeCharacter K) (Φ : (ι → 𝔸[K]) → ℂ) (s : ℂ) (r : α → ι) (e : β ≃ α) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinRows ν η Φ s (r ∘ e) g = mirabolicEisensteinRows ν η Φ s r g := by
  rw [mirabolicEisensteinRows_def, mirabolicEisensteinRows_def,
    ← adelePiThetaMellin_comp_equiv ν e]
  congr 2
  ext y
  congr 1
  ext j
  simp [vecMul, dotProduct, e.sum_comp fun i ↦ y i * g (r i) j]

end Rows

/-- **The term attached to one row.** In the half-plane `1 < σ + n Re s`, with `σ` the shift of `η`,
where the Tate integral defining the mirabolic section converges, the term attached to the row `i`
is the mirabolic section at the row `i`. The Haar measure on the idele class group is the one
induced by that on the ideles. -/
theorem mirabolicEisensteinRows_eq_mirabolicSection [Unique α]
    [MeasurableSpace (IdeleGroup (𝓞 K) K)] [BorelSpace (IdeleGroup (𝓞 K) K)]
    {μ : Measure (IdeleGroup (𝓞 K) K)} [μ.IsHaarMeasure] {D : Set (IdeleGroup (𝓞 K) K)}
    (hD : IsFundamentalDomain (IdeleGroup.principalSubgroup (𝓞 K) K) D μ) {η : HeckeCharacter K}
    {Φ : (ι → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) {s : ℂ}
    (hs : 1 < η.shift + Fintype.card ι * s.re) (r : α → ι) (g : GL ι 𝔸[K]) :
    mirabolicEisensteinRows ((μ.restrict D).map QuotientGroup.mk) η Φ s r g =
      mirabolicSection μ η Φ s (r default) g := by
  have := hD.isHaarMeasure_map_ideleClassGroup_mk
  have hrow (y : α → 𝔸[K]) : y ᵥ* (g : Matrix ι ι 𝔸[K]).submatrix r id =
      y default • (g : Matrix ι ι 𝔸[K]).row (r default) := by
    ext j
    simp [vecMul, dotProduct]
  have hF := comp_smul_row_mem_adeleSchwartzBruhat g (r default) hΦ
  rw [mirabolicEisensteinRows_def, mirabolicSection_def]
  simp only [hrow]
  rw [← integral_mul_adelePiTheta _ (comp_eval_mem_adelePiSchwartzBruhat_iff.2 hF)
    (by simpa using hs)]
  simp only [adelePiTheta_eq_adelicTheta]
  congr 1
  exact (integral_mul_adelicTheta hD
    ((continuous_of_mem_adeleSchwartzBruhat hF).comp Units.continuous_val).measurable
    (Units.continuous_val.comp (map_continuous _)).measurable
    (integrable_mirabolicSection_integrand μ hΦ hs (r default) g)).2

omit [DecidableEq ι] in
/-- The combination of the rows of `h` with coefficients `(u, v)`, for a splitting of the rows into
two blocks. -/
private theorem sumElim_comp_symm_vecMul (e : α ⊕ β ≃ ι) (h : Matrix ι ι 𝔸[K]) (u : α → 𝔸[K])
    (v : β → 𝔸[K]) :
    (Sum.elim u v ∘ e.symm) ᵥ* h =
      u ᵥ* h.submatrix (e ∘ Sum.inl) id + v ᵥ* h.submatrix (e ∘ Sum.inr) id := by
  ext j
  simp [vecMul, dotProduct, ← e.sum_comp]

variable [MeasurableSpace (IdeleClassGroup (𝓞 K) K)] [DecidableEq α] [DecidableEq β]

/-- The continued Eisenstein series at `n(X) g`, as a continued Mellin transform on `𝔸^(α ⊕ β)`. -/
private theorem mirabolicEisensteinContinuation_reindexGL_upperBlockGL_mul
    (ν : Measure (IdeleClassGroup (𝓞 K) K)) (e : α ⊕ β ≃ ι) (Φ : (ι → 𝔸[K]) → ℂ)
    (η : HeckeCharacter K) (s : ℂ) (g : GL ι 𝔸[K]) (X : Matrix α β 𝔸[K]) :
    mirabolicEisensteinContinuation ν η Φ s (e.reindexGL 𝔸[K] (upperBlockGL X) * g) =
      (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ^ s * adelePiThetaMellin ν
        (fun z ↦ Φ (((z ᵥ* (upperBlockGL X : Matrix (α ⊕ β) (α ⊕ β) 𝔸[K])) ∘ e.symm) ᵥ*
          (g : Matrix ι ι 𝔸[K]))) (η * normPow K (Fintype.card ι * s)) := by
  have hdet : GeneralLinearGroup.det (e.reindexGL 𝔸[K] (upperBlockGL X)) = 1 :=
    Units.ext (by simp)
  rw [mirabolicEisensteinContinuation_def, GeneralLinearGroup.ideleNorm_det_mul_cpow, hdet,
    map_one, Units.val_one, NNReal.coe_one, Complex.ofReal_one, Complex.one_cpow, one_mul,
    ← adelePiThetaMellin_comp_equiv ν e]
  congr 2
  ext x
  simp only [Units.val_mul, ← vecMul_vecMul, e.coe_reindexGL]
  rw [submatrix_vecMul_equiv, e.symm_symm]

variable [BorelSpace (IdeleClassGroup (𝓞 K) K)]
  (ν : Measure (IdeleClassGroup (𝓞 K) K)) [ν.IsHaarMeasure] {Φ : (ι → 𝔸[K]) → ℂ}

/-- **Constant terms of mirabolic Eisenstein series along maximal parabolic subgroups.** Split the
`n` rows into two blocks by `e : α ⊕ β ≃ ι`, and let `n(X)`, `X ∈ M_{α × β}(𝔸)`, be the elements of
the corresponding unipotent group. For `Φ ∈ S(𝔸^n)` and all `s`, `η` and `g`, the mean over
`M_{α × β}(𝔸) / M_{α × β}(K)` of `X ↦ E(n(X) g, s; Φ, η)`, with `E` the continued Eisenstein series,
is the term of the rows in `β` for `(Φ, η, s)` at `g`, plus the term of the rows in `α` for
`(Φ̂, η⁻¹, 1 - s)` at the inverse transpose of `g`. At the poles both sides use the value `0` of the
polar terms. -/
theorem quotientMean_mirabolicEisensteinContinuation_reindexGL_upperBlockGL_mul (e : α ⊕ β ≃ ι)
    (hΦ : Φ ∈ adelePiSchwartzBruhat K ι) (η : HeckeCharacter K) (s : ℂ) (g : GL ι 𝔸[K]) :
    ((principalMatrixSubgroup K α β).quotientMean fun X ↦
        mirabolicEisensteinContinuation ν η Φ s (e.reindexGL 𝔸[K] (upperBlockGL X) * g)) =
      mirabolicEisensteinRows ν η Φ s (e ∘ Sum.inr) g +
        mirabolicEisensteinRows ν η⁻¹ (adelePiFourier K ι Φ) (1 - s) (e ∘ Sum.inl)
          (GeneralLinearGroup.inverseTranspose g) := by
  let f : (α ⊕ β → 𝔸[K]) → ℂ := fun z ↦ Φ ((z ∘ e.symm) ᵥ* (g : Matrix ι ι 𝔸[K]))
  have hΦg := comp_vecMul_mem_adelePiSchwartzBruhat g hΦ
  have hf : f ∈ adelePiSchwartzBruhat K (α ⊕ β) := comp_equiv_mem_adelePiSchwartzBruhat e.symm hΦg
  have hcard : (Fintype.card ι : ℂ) = Fintype.card α + Fintype.card β := by
    rw [← Fintype.card_congr e, Fintype.card_sum, Nat.cast_add]
  have hd : (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (coe_ideleNorm_pos _).ne'
  have hχ : (η * normPow K (Fintype.card ι * s) * normPow K (-Fintype.card β))⁻¹ *
      normPow K (Fintype.card α) = η⁻¹ * normPow K (Fintype.card ι * (1 - s)) := by
    rw [mul_assoc η, ← normPow_add, mul_inv η, ← normPow_neg, mul_assoc η⁻¹, ← normPow_add]
    congr 2
    linear_combination -hcard
  -- the transform of the integral of `f` along the second block
  have hF : adelePiFourier K α (fun x ↦ ∫ y, f (Sum.elim x y)
      ∂Measure.pi fun _ : β ↦ adeleSelfDualHaar K) = fun u ↦
        (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) : ℂ)⁻¹ * adelePiFourier K ι Φ
          (u ᵥ* (GeneralLinearGroup.inverseTranspose g : Matrix ι ι 𝔸[K]).submatrix
            (e ∘ Sum.inl) id) := by
    ext u
    have h := adelePiFourier_sumElim (integrable_of_mem_adelePiSchwartzBruhat hf) u 0
    simp only [adelePiPartialFourier_sumElim_zero] at h
    rw [← h, adelePiFourier_comp_equiv e.symm fun x ↦ Φ (x ᵥ* (g : Matrix ι ι 𝔸[K])),
      adelePiFourier_comp_vecMul_eq_inverseTranspose, Complex.real_smul, Complex.ofReal_inv,
      sumElim_comp_symm_vecMul, zero_vecMul, add_zero]
  simp only [mirabolicEisensteinContinuation_reindexGL_upperBlockGL_mul,
    AddSubgroup.quotientMean_const_mul]
  rw [quotientMean_adelePiThetaMellin_comp_vecMul_upperBlockGL ν hf,
    ← adelePiThetaMellin_adelePiFourier ν (integral_comp_sumElim_mem_adelePiSchwartzBruhat hf),
    hχ, hF, adelePiThetaMellin_const_mul ν _ fun u : α → 𝔸[K] ↦ adelePiFourier K ι Φ
      (u ᵥ* (GeneralLinearGroup.inverseTranspose g : Matrix ι ι 𝔸[K]).submatrix (e ∘ Sum.inl) id),
    mirabolicEisensteinRows_def, mirabolicEisensteinRows_def, mul_add,
    GeneralLinearGroup.ideleNorm_det_inverseTranspose_cpow, neg_sub, Complex.cpow_sub _ _ hd,
    Complex.cpow_one, div_eq_mul_inv, mul_assoc]
  simp only [f, sumElim_comp_symm_vecMul, zero_vecMul, zero_add]

/-- **Constant terms of `GL₂` Eisenstein series.** For `Φ ∈ S(𝔸²)` and all `s`, `η` and `g`, the
mean over `𝔸 / K` of `x ↦ E((1 x; 0 1) g, s; Φ, η)`, with `E` the continued Eisenstein series, is
the term of the second row for `(Φ, η, s)` at `g`, plus the term of the first row for
`(Φ̂, η⁻¹, 1 - s)` at the inverse transpose of `g`. At the poles both sides use the value `0` of the
polar terms. -/
theorem quotientMean_mirabolicEisensteinContinuation_upperRightHom_mul
    {Φ : (Fin 2 → 𝔸[K]) → ℂ} (hΦ : Φ ∈ adelePiSchwartzBruhat K (Fin 2)) (η : HeckeCharacter K)
    (s : ℂ) (g : GL (Fin 2) 𝔸[K]) :
    ((AdeleRing.principalSubgroup (𝓞 K) K).quotientMean fun x ↦
        mirabolicEisensteinContinuation ν η Φ s (GeneralLinearGroup.upperRightHom x * g)) =
      mirabolicEisensteinRows ν η Φ s (fun _ : Unit ↦ 1) g +
        mirabolicEisensteinRows ν η⁻¹ (adelePiFourier K (Fin 2) Φ) (1 - s) (fun _ : Unit ↦ 0)
          (GeneralLinearGroup.inverseTranspose g) := by
  let e : Unit ⊕ Unit ≃ Fin 2 :=
    (Equiv.sumCongr (Equiv.ofUnique _ _) (Equiv.ofUnique _ _)).trans
      (finSumFinEquiv (m := 1) (n := 1))
  have hr : e ∘ Sum.inr = fun _ : Unit ↦ 1 := by ext i; rfl
  have hl : e ∘ Sum.inl = fun _ : Unit ↦ 0 := by ext i; rfl
  rw [← hr, ← hl, ← quotientMean_mirabolicEisensteinContinuation_reindexGL_upperBlockGL_mul ν e hΦ]
  let E : 𝔸[K] ≃ₜ+ Matrix Unit Unit 𝔸[K] :=
    { (Matrix.uniqueAddEquiv (m := Unit) (n := Unit) (A := 𝔸[K])).symm with
      continuous_toFun := continuous_matrix fun _ _ ↦ continuous_id
      continuous_invFun := continuous_id.matrix_elem _ _ }
  have hE (x : 𝔸[K]) : GeneralLinearGroup.upperRightHom x =
      e.reindexGL 𝔸[K] (upperBlockGL (E x)) := by
    have h0 : e.symm 0 = .inl () := by rw [e.symm_apply_eq]; rfl
    have h1 : e.symm 1 = .inr () := by rw [e.symm_apply_eq]; rfl
    have hx (i j : Unit) : E x i j = x := rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h1, hx]
  simp only [hE]
  refine AddSubgroup.quotientMean_comp_continuousAddEquiv _ _ E ?_ (F := fun X ↦
    mirabolicEisensteinContinuation ν η Φ s (e.reindexGL 𝔸[K] (upperBlockGL X) * g)) ?_
  · ext X
    rw [mem_principalMatrixSubgroup]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨of fun _ _ ↦ a, rfl⟩
    · rintro ⟨T, rfl⟩
      exact ⟨_, ⟨T () (), rfl⟩, rfl⟩
  · intro X T hT
    obtain ⟨T, rfl⟩ := (mem_principalMatrixSubgroup K).1 hT
    have h : e.reindexGL 𝔸[K] (upperBlockGL (X + T.map (algebraMap K 𝔸[K]))) =
        GeneralLinearGroup.map (algebraMap K 𝔸[K]) (e.reindexGL K (upperBlockGL T)) *
          e.reindexGL 𝔸[K] (upperBlockGL X) := by
      rw [add_comm, upperBlockGL_add, map_mul, ← GeneralLinearGroup.map_upperBlockGL]
      congr 1
      ext
      simp
    rw [h, mul_assoc, mirabolicEisensteinContinuation_map_mul]

end TauCeti.GlobalNumberFields
