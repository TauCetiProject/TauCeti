/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Subalgebra.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.NumberTheory.NumberField.CMField.UnimodularHermitian
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal

/-!
# The Siegel bracket `T[γ]` and maximal integral lattices

Let `E` be a CM field with Weil data `W = (j, α, υ)`, and `t = j α (conj α)` the finite idele of
`TauCeti.WeilData.scaleIdele`, which generates the inverse different. For a matrix `T` over `E`
and a matrix `γ` of finite adeles, the **Siegel bracket** is

`T[γ] = t⁻¹ γ* T γ`  (`TauCeti.WeilData.siegelBracket`).

It is the Gram matrix of the form `t⁻¹ T` on the columns of `γ`. As `t` generates the inverse
different, the lattice spanned by the columns of `γ` lies in its dual for the self-dual character
`ψ₀` exactly when `T[γ]` is integral, and equals its dual exactly when `T[γ]` is integral with
integral inverse. The finite adeles integral at the places of a set `S` are
`IsDedekindDomain.FiniteAdeleRing.sIntegralAdeles (𝓞 E) E Sᶜ`.

## Main results

* `TauCeti.WeilData.siegelBracket_mul`: `T[γ r] = r* T[γ] r`.
* `TauCeti.WeilData.siegelBracket_j_smul`: `(j J)[M] = (α⁻¹ M)* J (α⁻¹ M)`.
* `TauCeti.WeilData.det_siegelBracket`: `det T[γ] = t⁻ⁿ conj(det γ) det T det γ` for `γ` of size
  `n`.
* `TauCeti.WeilData.isUnit_det_siegelBracket`: `T[γ]` is invertible for `det T ≠ 0` and `γ`
  invertible.
* `TauCeti.WeilData.exists_siegelBracket_mul_eq_one`: for skew-hermitian `T` with `det T ≠ 0`,
  if `T[γ]` is unimodular at the places of a set `S` stable under conjugation and `T[1]` at the
  others, then `T[(e_S γ + 1 - e_S) κ] = 1` for some `κ ∈ GL_p(Ô)`.
* `TauCeti.WeilData.exists_forall_inv_mul_mem_matrix_sIntegralAdeles`: for `det T ≠ 0` and a set
  `S` of finite places stable under conjugation, every nonempty set of `γ ∈ GL_p(𝔸_f)` with `T[γ]`
  integral at `S` has a member whose lattice at `S` is maximal.

## Attribution

Adapted from `New.Exchange.siegelBracket`, `New.Exchange.isUnit_det_siegelBracket`,
`New.Exchange.dualIndex` and `New.Exchange.dualIndex_lt_dualIndex_mul_of_det_inv_notMem` in
`src/Lib/SiegelWeil/SingularForms/UnimodularCoefficients.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There a lattice of least index in its dual is
chosen; here the determinants of `T[γ]` define integral ideals, and a maximal lattice exists since
divisibility of ideals is well founded.
`TauCeti.WeilData.exists_siegelBracket_mul_eq_one` is adapted from the gluing step of
`centreCoeff_eq_zero_of_unimodular_on_compl` and from
`New.Exchange.SplitTameChar.isIntMatrix_glue_hermitian` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of the same repository and commit.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {p q r : Type*} [Fintype p]

/-! ### The Siegel bracket -/

/-- The **Siegel bracket** `T[γ] = t⁻¹ γ* T γ` of a matrix `T` over `E` and a matrix `γ` of finite
adeles: the Gram matrix of `t⁻¹ T` on the columns of `γ`, where `t = j α (conj α)` is
`TauCeti.WeilData.scaleIdele`. -/
def siegelBracket (T : Matrix p p E) (γ : Matrix p q 𝔸ᶠ[E]) : Matrix q q 𝔸ᶠ[E] :=
  (↑W.scaleIdele⁻¹ : 𝔸ᶠ[E]) • (γᴴ * T.map (algebraMap E _) * γ)

/-- The defining formula `T[γ] = t⁻¹ γ* T γ`. -/
theorem siegelBracket_def (T : Matrix p p E) (γ : Matrix p q 𝔸ᶠ[E]) :
    W.siegelBracket T γ = (↑W.scaleIdele⁻¹ : 𝔸ᶠ[E]) • (γᴴ * T.map (algebraMap E _) * γ) :=
  (rfl)

/-- `t T[γ] = γ* T γ`. -/
theorem scaleIdele_smul_siegelBracket (T : Matrix p p E) (γ : Matrix p q 𝔸ᶠ[E]) :
    (W.scaleIdele : 𝔸ᶠ[E]) • W.siegelBracket T γ = γᴴ * T.map (algebraMap E _) * γ := by
  rw [siegelBracket_def, smul_smul, Units.mul_inv, one_smul]

/-- **Change of basis**: `T[γ r] = r* T[γ] r`. -/
theorem siegelBracket_mul [Fintype q] (T : Matrix p p E) (γ : Matrix p q 𝔸ᶠ[E])
    (x : Matrix q r 𝔸ᶠ[E]) :
    W.siegelBracket T (γ * x) = xᴴ * W.siegelBracket T γ * x := by
  simp only [siegelBracket_def, conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc]

/-- `T[γ]* = -(T*)[γ]`, as `t` is purely imaginary. In particular `T[γ]` is skew-hermitian for
hermitian `T`. -/
@[simp]
theorem conjTranspose_siegelBracket (T : Matrix p p E) (γ : Matrix p q 𝔸ᶠ[E]) :
    (W.siegelBracket T γ)ᴴ = -W.siegelBracket Tᴴ γ := by
  have hT : (T.map (algebraMap E 𝔸ᶠ[E]))ᴴ = Tᴴ.map (algebraMap E 𝔸ᶠ[E]) :=
    (conjTranspose_map _ algebraMap_star_comm).symm
  rw [siegelBracket_def, siegelBracket_def, conjTranspose_smul, star_coe_scaleIdele_inv, neg_smul,
    conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hT, Matrix.mul_assoc]

/-- `(j J)[M] = (α⁻¹ M)* J (α⁻¹ M)`: the Siegel bracket of `j J` is the Gram matrix of `J` on the
columns of `α⁻¹ M`, as `t = j α (conj α)`. -/
theorem siegelBracket_j_smul (J : Matrix p p E) (M : Matrix p q 𝔸ᶠ[E]) :
    W.siegelBracket (W.j • J) M =
      ((↑W.α⁻¹ : 𝔸ᶠ[E]) • M)ᴴ * J.map (algebraMap E _) * ((↑W.α⁻¹ : 𝔸ᶠ[E]) • M) := by
  have hJ : (W.j • J).map (algebraMap E 𝔸ᶠ[E]) = algebraMap E 𝔸ᶠ[E] W.j • J.map (algebraMap E _) :=
    by ext; simp
  have key : (↑W.scaleIdele⁻¹ : 𝔸ᶠ[E]) * algebraMap E _ W.j =
      star (↑W.α⁻¹ : 𝔸ᶠ[E]) * (↑W.α⁻¹ : 𝔸ᶠ[E]) := by
    have h₁ : (W.α : 𝔸ᶠ[E]) * ↑W.α⁻¹ = 1 := Units.mul_inv _
    have h₂ : star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E]) = 1 := by
      rw [← star_mul, Units.inv_mul, star_one]
    rw [Units.inv_mul_eq_iff_eq_mul, coe_scaleIdele]
    calc algebraMap E 𝔸ᶠ[E] W.j
        = algebraMap E 𝔸ᶠ[E] W.j * ((W.α : 𝔸ᶠ[E]) * ↑W.α⁻¹) *
            (star (W.α : 𝔸ᶠ[E]) * star (↑W.α⁻¹ : 𝔸ᶠ[E])) := by rw [h₁, h₂, mul_one, mul_one]
      _ = _ := by ring
  rw [siegelBracket_def, hJ]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [key]
  ring

variable [DecidableEq p]

/-- `det T[γ] = t⁻ⁿ conj(det γ) det T det γ` for square `T` and `γ` of size `n`. -/
theorem det_siegelBracket (T : Matrix p p E) (γ : Matrix p p 𝔸ᶠ[E]) :
    (W.siegelBracket T γ).det = (↑W.scaleIdele⁻¹ : 𝔸ᶠ[E]) ^ Fintype.card p *
      (star γ.det * algebraMap E _ T.det * γ.det) := by
  rw [siegelBracket_def, det_smul, det_mul, det_mul, det_conjTranspose, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- `T[γ]` is invertible for invertible `T` and `γ`. -/
theorem isUnit_det_siegelBracket {T : Matrix p p E} (hT : T.det ≠ 0) {γ : Matrix p p 𝔸ᶠ[E]}
    (hγ : IsUnit γ.det) : IsUnit (W.siegelBracket T γ).det := by
  rw [det_siegelBracket]
  exact (W.scaleIdele⁻¹.isUnit.pow _).mul ((hγ.star.mul (hT.isUnit.map _)).mul hγ)

/-- **Gluing unimodular lattices.** Let `S` be a set of finite places stable under conjugation,
`e_S` its indicator, `T` skew-hermitian with `det T ≠ 0`, and `γ` invertible. If `T[γ]` is
unimodular at the places of `S` and `T[1] = t⁻¹ T` is unimodular at the other places, then the
columns of `(e_S γ + (1 - e_S)) κ` are orthonormal for `t⁻¹ T` for some `κ ∈ GL_p(Ô)`, when `E`
contains primitive fourth and seventh roots of unity. -/
theorem exists_siegelBracket_mul_eq_one {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : HeightOneSpectrum.conjPlace ⁻¹' S = S) {T : Matrix p p E} (hT : Tᴴ = -T)
    (hdet : T.det ≠ 0) {γ : Matrix p p 𝔸ᶠ[E]} (hγ : IsUnit γ.det)
    (h₁ : W.siegelBracket T γ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix)
    (h₁' : (W.siegelBracket T γ)⁻¹ ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix)
    (h₂ : W.siegelBracket T (1 : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E S).matrix)
    (h₂' : (W.siegelBracket T (1 : Matrix p p 𝔸ᶠ[E]))⁻¹ ∈ (sIntegralAdeles (𝓞 E) E S).matrix) :
    ∃ κ : GL p 𝔸ᶠ[E], (∀ i j, (κ : Matrix p p 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) ∧
      (∀ i j, ((κ⁻¹ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) ∧
      W.siegelBracket T ((indicatorOne (K := E) S • γ + (1 - indicatorOne (K := E) S) • 1) *
        (κ : Matrix p p 𝔸ᶠ[E])) = 1 := by
  set e := indicatorOne (K := E) S
  have he : IsIdempotentElem e := isIdempotentElem_indicatorOne S
  have hse : star e = e := by rw [star_indicatorOne, hS]
  -- the bracket of the glued matrix is `e T[γ] + (1 - e) T[1]`
  have hG : W.siegelBracket T (e • γ + (1 - e) • 1) =
      e • W.siegelBracket T γ + (1 - e) • W.siegelBracket T (1 : Matrix p p 𝔸ᶠ[E]) := by
    simp only [siegelBracket_def, conjTranspose_add, conjTranspose_smul, hse, star_sub,
      star_one, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, Matrix.one_mul, Matrix.mul_one, he.eq,
      he.mul_one_sub_self, he.one_sub_mul_self, he.one_sub.eq, zero_smul, add_zero, zero_add]
    rw [mul_comm _ e, mul_comm _ (1 - e)]
  -- it is integral with integral inverse `e T[γ]⁻¹ + (1 - e) T[1]⁻¹`
  have hint {M N : Matrix p p 𝔸ᶠ[E]} (hM : M ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix)
      (hN : N ∈ (sIntegralAdeles (𝓞 E) E S).matrix) (i j : p) :
      (e • M + (1 - e) • N) i j ∈ integralAdeles (𝓞 E) E := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine add_mem ((indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles S _).2
      (Subalgebra.mem_matrix.1 hM i j)) ?_
    rw [one_sub_indicatorOne, indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles,
      compl_compl]
    exact Subalgebra.mem_matrix.1 hN i j
  have hGG : (e • W.siegelBracket T γ + (1 - e) • W.siegelBracket T (1 : Matrix p p 𝔸ᶠ[E])) *
      (e • (W.siegelBracket T γ)⁻¹ + (1 - e) • (W.siegelBracket T 1)⁻¹) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, he.eq, he.mul_one_sub_self, he.one_sub_mul_self, he.one_sub.eq, zero_smul,
      add_zero, zero_add, mul_nonsing_inv _ (W.isUnit_det_siegelBracket hdet hγ),
      mul_nonsing_inv _ (W.isUnit_det_siegelBracket hdet (γ := (1 : Matrix p p 𝔸ᶠ[E]))
        (by rw [det_one]; exact isUnit_one))]
    rw [← add_smul, add_sub_cancel, one_smul]
  -- it is hermitian, as `T` is skew-hermitian, so it has an orthonormal basis over `Ô`
  have hGh : (e • W.siegelBracket T γ +
      (1 - e) • W.siegelBracket T (1 : Matrix p p 𝔸ᶠ[E])).IsHermitian := by
    rw [IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_sub,
      star_one, hse, conjTranspose_siegelBracket, conjTranspose_siegelBracket, hT]
    simp only [siegelBracket_def, Matrix.map_neg _ (map_neg (algebraMap E 𝔸ᶠ[E])),
      Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_neg]
  obtain ⟨κ, hκ, hκ', hκG⟩ := hGh.exists_conjTranspose_mul_mul_eq_one_of_mem_integralAdeles h₄ h₇
    (hint h₁ h₂) (hint h₁' h₂') hGG
  exact ⟨κ, hκ, hκ', by rw [siegelBracket_mul, hG, hκG]⟩

/-! ### Maximal integral lattices -/

/-- **Maximal integral lattices.** Let `det T ≠ 0`, let `S` be a set of finite places stable under
conjugation, and let `P` be a nonempty set of `γ ∈ GL_p(𝔸_f)` for which `T[γ]` is integral at `S`.
Then some `γ ∈ P` spans a maximal lattice at `S` among those of `P`: if `γ' ∈ P` spans a lattice
containing that of `γ` at `S`, that is, `γ'⁻¹ γ` is integral at `S`, then the two lattices are equal
at `S`, that is, `γ⁻¹ γ'` is integral at `S` too. -/
theorem exists_forall_inv_mul_mem_matrix_sIntegralAdeles {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : HeightOneSpectrum.conjPlace ⁻¹' S = S) {T : Matrix p p E} (hT : T.det ≠ 0)
    {P : Set (GL p 𝔸ᶠ[E])} (hP : P.Nonempty)
    (h_int : ∀ γ ∈ P, W.siegelBracket T (γ : Matrix p p 𝔸ᶠ[E]) ∈
      (sIntegralAdeles (𝓞 E) E Sᶜ).matrix) :
    ∃ γ ∈ P, ∀ γ' ∈ P,
      ((γ'⁻¹ * γ : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) ∈ (sIntegralAdeles (𝓞 E) E Sᶜ).matrix →
        ((γ⁻¹ * γ' : GL p 𝔸ᶠ[E]) : Matrix p p 𝔸ᶠ[E]) ∈
          (sIntegralAdeles (𝓞 E) E Sᶜ).matrix := by
  -- choose `γ` with `δ γ = det T[γ]` minimal for divisibility at `S`
  let δ (γ : GL p 𝔸ᶠ[E]) : 𝔸ᶠ[E]ˣ :=
    (W.isUnit_det_siegelBracket hT ((isUnit_iff_isUnit_det _).1 γ.isUnit)).unit
  obtain ⟨-, ⟨γ, hγ, rfl⟩, h_min⟩ := exists_mem_forall_eq_mul_imp_mem_sIntegralUnits
    (hP.image δ) (Set.forall_mem_image.2 fun γ hγ ↦ Subalgebra.det_mem (h_int γ hγ))
  refine ⟨γ, hγ, fun γ' hγ' hx_int ↦ ?_⟩
  set x : GL p 𝔸ᶠ[E] := γ'⁻¹ * γ with hx
  have hd : (x.det : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E Sᶜ := Subalgebra.det_mem hx_int
  have hd_star : star (x.det : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E Sᶜ :=
    star_mem_sIntegralAdeles_iff.2 (by rwa [Set.preimage_compl, hS])
  -- `δ γ = δ γ' * N` for the norm `N` of `det x`, so `N` is a unit at `S`, and so is `det x`
  have hδ : δ γ = δ γ' * (star x.det * x.det) := by
    ext1
    have : (γ : Matrix p p 𝔸ᶠ[E]) = γ' * x := by
      rw [← Units.val_mul, hx, mul_inv_cancel_left]
    simp only [δ, IsUnit.unit_spec, Units.val_mul, Units.coe_star, this, siegelBracket_mul,
      det_mul, det_conjTranspose, GeneralLinearGroup.val_det_apply]
    ring
  have hN := h_min _ ⟨γ', hγ', rfl⟩ _ (mul_mem hd_star hd) hδ
  have h_inv : (↑x.det⁻¹ : 𝔸ᶠ[E]) ∈ sIntegralAdeles (𝓞 E) E Sᶜ := by
    rw [show x.det⁻¹ = (star x.det * x.det)⁻¹ * star x.det by group]
    exact mul_mem (mem_sIntegralUnits_iff_mem_sIntegralAdeles.1 hN).2 hd_star
  rw [show γ⁻¹ * γ' = x⁻¹ by simp [hx]]
  exact Subalgebra.mem_matrix.2 ((GeneralLinearGroup.mem_range_map_val_iff _ x).1
    ((GeneralLinearGroup.mem_range_map_val_iff_inv_det_mem _ x).2
      ⟨Subalgebra.mem_matrix.1 hx_int, h_inv⟩)).2

end TauCeti.WeilData
