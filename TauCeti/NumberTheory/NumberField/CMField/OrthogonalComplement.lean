/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Matrix
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GeneralizedIndex
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.LinearAlgebra.Matrix.Column.RowPartitioned
import TauCeti.LinearAlgebra.Matrix.Determinant.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.OrthogonalComplement
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.UnimodularFrame

/-!
# Jacobi's identity for an orthogonal complement over the integral finite adeles

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô` the integral ones, `[·]` the generalised
index and `Mᴴ` the conjugate transpose for complex conjugation on `𝔸_f`
(`NumberField.IsCMField.finiteAdeleConj`). A matrix over `𝔸_f` is *integral* if its entries lie
in `Ô`. Let `F` be a `ν × α` matrix and `n` a `ν × β` matrix with `Fᴴ J n = 0` and
`#α + #β = #ν`, and let `F` have a left inverse over `𝔸_f` or `[det (Fᴴ J F)] ≠ 0`. Then

* for `J` hermitian and invertible and `n` with a left inverse over `𝔸_f`, every `u` with
  `nᴴ J u = 0` is `F v` for some `v` over `𝔸_f`
  (`NumberField.IsCMField.exists_eq_mulVec_of_mulVec_eq_zero`): the matrix stacking `nᴴ J` over a
  left inverse of `F` is invertible (`Matrix.eq_mulVec_mulVec_of_mulVec_eq_zero`);
* for `J` integral with an integral inverse, `n` integral with an integral left inverse and `F`
  integral, `[det (Fᴴ J F)] = [det (nᴴ J n)] · i²`, where `i` is the index of the integral vectors
  `Ô^α` in `{y : F y ∈ Ô^ν}`
  (`NumberField.IsCMField.genIndex_det_eq_genIndex_det_mul_relIndex_sq`).

The proof of the second completes `n` to an element `g` of `GL_ν(Ô)`
(`IsDedekindDomain.FiniteAdeleRing.exists_submatrix_eq_of_mul_eq_one`). With `J₂ = Jᴴ`, for which
`nᴴ J₂ F = 0`, the columns of `k = g H_{·, α}`, for `H` the inverse of `G = gᴴ J₂ g`, are an
integral basis of the `J₂`-orthogonal complement of `n` with integral left inverse
`λ = (gᴴ J₂)_{α, ·}` (`TauCeti/LinearAlgebra/Matrix/OrthogonalComplement.lean`), and the twisted
Jacobi identity gives `det (kᴴ J₂ k) = conj (det H * det (nᴴ J₂ n))` with `[det H] = 1`. Then
`F = k C` for the integral square matrix `C = λ F`, so `[det (Fᴴ J F)] = [det C]² [det (nᴴ J n)]`
by `det (Xᴴ J₂ X) = conj (det (Xᴴ J X))` and `[conj x] = [x]`. Finally the index `i` is `[det C]`
(`NumberField.FiniteAdeleRing.relIndex_comap_mulVecLin_eq_genIndex_det`).

The generic matrix lemmas are stated with the entrywise conjugate transpose `(M.map conj)ᵀ`; they
are applied through `Matrix.conjTranspose_eq_transpose_map_finiteAdeleConj`.

## Main results

* `NumberField.IsCMField.exists_basis_orthogonalComplement`: for a unimodular `J` and a primitive
  `n`, integral `k` and `L` with `L k = 1`, `nᴴ J k = 0`, whose columns span the `J`-orthogonal
  complement of `n`.
* `NumberField.IsCMField.exists_eq_mulVec_of_mulVec_eq_zero`: the `J`-orthogonal complement of
  a split frame `n` is spanned by the columns of `F`.
* `NumberField.IsCMField.genIndex_det_eq_genIndex_det_mul_relIndex_sq`: Jacobi's identity
  `[det (Fᴴ J F)] = [det (nᴴ J n)] · i²`.

## References

The statements follow `New.Filling.jacobi_perp_discriminant` (in the case without an added
block) in the file `src/Lib/General/NumberTheory/LatticeCovolumes.lean` of the folder `grh` of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.FiniteAdeleRing
open Matrix
open scoped NumberField.AdeleRing

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ν β α : Type*} [Fintype ν] [DecidableEq ν] [Fintype β] [DecidableEq β] [Fintype α]
  [DecidableEq α]

/-- The common construction behind Jacobi's identity: complete `n` to `g ∈ GL_ν(Ô)`, and take the
basis `k = g H_{·, α}` of the `J`-orthogonal complement of `n`, with left inverse `L`, and the
factor `c = det H`, where `H` is the inverse of `gᴴ J g`. -/
private theorem exists_basis {J J' : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]} (hJ' : J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν) :
    ∃ (k : Matrix ν α 𝔸ᶠ[E]) (L : Matrix α ν 𝔸ᶠ[E]) (c : 𝔸ᶠ[E]),
      ((∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) → ∀ i j, k i j ∈ integralAdeles (𝓞 E) E) ∧
      ((∀ i j, J i j ∈ integralAdeles (𝓞 E) E) → ∀ i j, L i j ∈ integralAdeles (𝓞 E) E) ∧
      ((∀ i j, J i j ∈ integralAdeles (𝓞 E) E) → (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) →
        genIndex E c = 1) ∧
      L * k = 1 ∧ nᴴ * J * k = 0 ∧ (∀ u, (nᴴ * J) *ᵥ u = 0 → u = k *ᵥ (L *ᵥ u)) ∧
      (∀ F : Matrix ν α 𝔸ᶠ[E], nᴴ * J * F = 0 → F = k * (L * F)) ∧
      det (kᴴ * J * k) = star (c * det (nᴴ * J * n)) := by
  obtain ⟨l, hl, hln⟩ := hl
  let e : β ⊕ α ≃ ν := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hab])
  obtain ⟨g, rfl⟩ :=
    exists_submatrix_eq_of_mul_eq_one (e.injective.comp Sum.inl_injective) hn hl hln
  set G := (integralGL E ν g : Matrix ν ν 𝔸ᶠ[E])
  set Gi := ((integralGL E ν g)⁻¹ : GL ν 𝔸ᶠ[E]).val
  have hG (i j) : G i j ∈ integralAdeles (𝓞 E) E := by
    simp only [G, integralGL_apply, SetLike.coe_mem]
  have hGi (i j) : Gi i j ∈ integralAdeles (𝓞 E) E := by
    simp only [Gi, integralGL_inv_apply, SetLike.coe_mem]
  have hGGi : G * Gi = 1 := (integralGL E ν g).mul_inv
  -- `H = Gi J' Giᴴ` is the inverse of `Gᴴ J G`.
  set H := Gi * J' * Giᴴ
  have hH : H * (Gᴴ * J * G) = 1 := by
    calc H * (Gᴴ * J * G)
      _ = Gi * J' * (Giᴴ * Gᴴ) * J * G := by simp only [H, Matrix.mul_assoc]
      _ = 1 := by
        rw [← conjTranspose_mul, hGGi, conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc Gi, hJ',
          Matrix.mul_one, mul_eq_one_comm.1 hGGi]
  -- the generic matrix lemmas take the entrywise form `(M.map conj)ᵀ` of `Mᴴ`
  have hH' : H * ((G.map (finiteAdeleConj E))ᵀ * J * G) = 1 := by
    rwa [← conjTranspose_eq_transpose_map_finiteAdeleConj]
  have hH_int (hJ'_int : ∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) (i j) :
      H i j ∈ integralAdeles (𝓞 E) E :=
    mul_apply_mem (mul_apply_mem hGi hJ'_int) (conjTranspose_apply_mem_integralAdeles hGi) i j
  refine ⟨G * H.submatrix id (e ∘ Sum.inr), (Gᴴ * J).submatrix (e ∘ Sum.inr) id, H.det,
    fun hJ'_int i j ↦ mul_apply_mem hG (fun i j ↦ hH_int hJ'_int _ _) i j,
    fun hJ_int i j ↦ mul_apply_mem (conjTranspose_apply_mem_integralAdeles hG) hJ_int _ _,
    fun hJ_int hJ'_int ↦ genIndex_det_eq_one_of_mul_eq_one (hH_int hJ'_int)
      (mul_apply_mem (mul_apply_mem (conjTranspose_apply_mem_integralAdeles hG) hJ_int) hG) hH,
    ?_, ?_, fun u hu ↦ ?_, fun F hF ↦ ?_, ?_⟩
  · simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      submatrix_mul_mul_submatrix_eq_one hH' e
  · simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      transpose_map_submatrix_mul_mul_eq_zero hH' e
  · -- the entries `e (α)` of `Gᴴ J u`
    rw [show (Gᴴ * J).submatrix (e ∘ Sum.inr) id *ᵥ u = ((Gᴴ * J) *ᵥ u) ∘ e ∘ Sum.inr by
      simpa only [Equiv.coe_refl, Equiv.refl_symm, Function.comp_id] using
        submatrix_mulVec_equiv (Gᴴ * J) u (e ∘ Sum.inr) (Equiv.refl ν)]
    simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      eq_mulVec_of_mulVec_eq_zero hH' e
        (by simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using hu)
  · -- the rows `e (α)` of `Gᴴ J F`
    rw [show (Gᴴ * J).submatrix (e ∘ Sum.inr) id * F = (Gᴴ * J * F).submatrix (e ∘ Sum.inr) id by
      simpa only [Equiv.coe_refl, submatrix_id_id] using
        submatrix_mul_equiv (Gᴴ * J) F (e ∘ Sum.inr) (Equiv.refl ν) id]
    simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using
      eq_mul_of_mul_eq_zero hH' e
        (by simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj] using hF)
  · simpa only [conjTranspose_eq_transpose_map_finiteAdeleConj, finiteAdeleConj_apply] using
      det_transpose_map_mul_mul_eq_map_det_mul_det hH' e

omit [DecidableEq ν] in
/-- If `F = k C` for a square matrix `C`, then `det C` is a unit as soon as `F` has a left
inverse or `[det (Fᴴ J F)] ≠ 0`. -/
private theorem isUnit_det {J : Matrix ν ν 𝔸ᶠ[E]} {F k : Matrix ν α 𝔸ᶠ[E]}
    {C : Matrix α α 𝔸ᶠ[E]} (hFk : F = k * C)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E (det (Fᴴ * J * F)) ≠ 0) :
    IsUnit C.det := by
  rcases hF with ⟨L, hL⟩ | h
  · exact isUnit_det_of_left_inverse (B := L * k) (by rw [Matrix.mul_assoc, ← hFk, hL])
  · have h_unit : IsUnit (det (Fᴴ * J * F)) := not_not.1 fun hc ↦ h (genIndex_eq_zero_iff.2 hc)
    rw [hFk, conjTranspose_mul,
      show Cᴴ * kᴴ * J * (k * C) = Cᴴ * (kᴴ * J * k) * C by simp only [Matrix.mul_assoc],
      det_mul] at h_unit
    exact isUnit_of_mul_isUnit_right h_unit

/-- **An integral basis of the orthogonal complement of a primitive matrix.** Let `J` be a `ν × ν`
matrix over `𝔸_f` with entries in `Ô` and an inverse with entries in `Ô`, and `n` a `ν × β`
matrix with entries in `Ô` and a left inverse with entries in `Ô`. For `#β + #α = #ν` there are
matrices `k : ν × α` and `L : α × ν` with entries in `Ô` such that `L k = 1`, `nᴴ J k = 0`, and
every `u` with `nᴴ J u = 0` is `k (L u)`. So the columns of `k` span the `J`-orthogonal
complement of `n`, and `u` is integral in it exactly when `L u` is. -/
theorem exists_basis_orthogonalComplement {J : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]}
    (hJ_int : ∀ i j, J i j ∈ integralAdeles (𝓞 E) E)
    (hJ' : ∃ J' : Matrix ν ν 𝔸ᶠ[E], (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) ∧ J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν) :
    ∃ (k : Matrix ν α 𝔸ᶠ[E]) (L : Matrix α ν 𝔸ᶠ[E]),
      (∀ i j, k i j ∈ integralAdeles (𝓞 E) E) ∧ (∀ i j, L i j ∈ integralAdeles (𝓞 E) E) ∧
      L * k = 1 ∧ nᴴ * J * k = 0 ∧ ∀ u, (nᴴ * J) *ᵥ u = 0 → u = k *ᵥ (L *ᵥ u) := by
  obtain ⟨J', hJ'_int, hJ'⟩ := hJ'
  obtain ⟨k, L, -, hk, hL, -, hLk, hnk, h_span, -, -⟩ := exists_basis hJ' hn hl hab
  exact ⟨k, L, hk hJ'_int, hL hJ_int, hLk, hnk, h_span⟩

/-- **The orthogonal complement of a split frame.** Let `J` be an invertible hermitian `ν × ν`
matrix over the finite adeles `𝔸_f` of a CM field, `n` a `ν × β` matrix with a left inverse, and
`F` a `ν × α` matrix with `Fᴴ J n = 0` and `#β + #α = #ν`. If `F` has a left inverse or
`[det (Fᴴ J F)] ≠ 0`, then every `u` with `nᴴ J u = 0` is `F v` for some `v`. -/
theorem exists_eq_mulVec_of_mulVec_eq_zero {J : Matrix ν ν 𝔸ᶠ[E]} {n : Matrix ν β 𝔸ᶠ[E]}
    {F : Matrix ν α 𝔸ᶠ[E]} (hJ : J.IsHermitian) (hJ_unit : IsUnit J.det)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], l * n = 1) (hFn : Fᴴ * J * n = 0)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E (det (Fᴴ * J * F)) ≠ 0)
    {u : ν → 𝔸ᶠ[E]} (hu : (nᴴ * J) *ᵥ u = 0) : ∃ v, u = F *ᵥ v := by
  obtain ⟨l, hln⟩ := hl
  let e : β ⊕ α ≃ ν := Fintype.equivOfCardEq (by rw [Fintype.card_sum, hab])
  -- a left inverse of `F`
  obtain ⟨L, hLF⟩ : ∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1 := by
    refine hF.elim id fun h ↦ ?_
    have hdet : IsUnit (det (Fᴴ * J * F)) := not_not.1 fun hc ↦ h (genIndex_eq_zero_iff.2 hc)
    exact ⟨(Fᴴ * J * F)⁻¹ * (Fᴴ * J), by rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet]⟩
  -- `nᴴ J` has the right inverse `J⁻¹ lᴴ`, and it kills `F` (the conjugate transpose of `hFn`)
  have hPB : (nᴴ * J) * (J⁻¹ * lᴴ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc J, mul_nonsing_inv _ hJ_unit, Matrix.one_mul,
      ← conjTranspose_mul, hln, conjTranspose_one]
  have hPF : (nᴴ * J) * F = 0 := by
    simpa [conjTranspose_mul, hJ.eq, Matrix.mul_assoc] using congrArg conjTranspose hFn
  exact ⟨L *ᵥ u, eq_mulVec_mulVec_of_mulVec_eq_zero e hPB hLF hPF hu⟩

/-- **Jacobi's identity for the orthogonal complement over `Ô`.** Let `J` be a `ν × ν`
matrix over the finite adeles `𝔸_f` of a CM field, with entries in `Ô` and an inverse with
entries in `Ô`; let `n` be a `ν × β` matrix with entries in `Ô` and a left inverse with entries in
`Ô`, and `F` a `ν × α` matrix with entries in `Ô`, with `Fᴴ J n = 0` and `#β + #α = #ν`. If `F` has
a left inverse or `[det (Fᴴ J F)] ≠ 0`, then `[det (Fᴴ J F)] = [det (nᴴ J n)] · i²`, where `i` is
the index of the integral vectors `Ô^α` in `{y : F y ∈ Ô^ν}`. -/
theorem genIndex_det_eq_genIndex_det_mul_relIndex_sq {J : Matrix ν ν 𝔸ᶠ[E]}
    {n : Matrix ν β 𝔸ᶠ[E]} {F : Matrix ν α 𝔸ᶠ[E]}
    (hJ_int : ∀ i j, J i j ∈ integralAdeles (𝓞 E) E)
    (hJ' : ∃ J' : Matrix ν ν 𝔸ᶠ[E], (∀ i j, J' i j ∈ integralAdeles (𝓞 E) E) ∧ J' * J = 1)
    (hn : ∀ i j, n i j ∈ integralAdeles (𝓞 E) E)
    (hl : ∃ l : Matrix β ν 𝔸ᶠ[E], (∀ i j, l i j ∈ integralAdeles (𝓞 E) E) ∧ l * n = 1)
    (hF_int : ∀ i j, F i j ∈ integralAdeles (𝓞 E) E) (hFn : Fᴴ * J * n = 0)
    (hab : Fintype.card β + Fintype.card α = Fintype.card ν)
    (hF : (∃ L : Matrix α ν 𝔸ᶠ[E], L * F = 1) ∨ genIndex E (det (Fᴴ * J * F)) ≠ 0) :
    genIndex E (det (Fᴴ * J * F)) = genIndex E (det (nᴴ * J * n)) *
      ((piIntegralAdeles (𝓞 E) E α).relIndex
        ((piIntegralAdeles (𝓞 E) E ν).comap F.mulVecLin.toAddMonoidHom) : ℚ) ^ 2 := by
  obtain ⟨J', hJ'_int, hJ'⟩ := hJ'
  -- The complement is taken for `Jᴴ`: the conjugate transpose of `Fᴴ J n = 0` is `nᴴ Jᴴ F = 0`.
  have hJ₂' : J'ᴴ * Jᴴ = 1 := by rw [← conjTranspose_mul, mul_eq_one_comm.1 hJ', conjTranspose_one]
  have hnF : nᴴ * Jᴴ * F = 0 := by
    simpa [conjTranspose_mul, Matrix.mul_assoc] using congrArg conjTranspose hFn
  have hJt_int := conjTranspose_apply_mem_integralAdeles hJ_int
  have hJ't_int := conjTranspose_apply_mem_integralAdeles hJ'_int
  obtain ⟨k, L, c, hk, hL, hc, -, -, -, h_spanF, hk_det⟩ := exists_basis hJ₂' hn hl hab
  have hFk := h_spanF F hnF
  -- replacing `J` by `Jᴴ` conjugates the Gram determinant: `(Xᴴ J X)ᴴ = Xᴴ Jᴴ X`
  have hF_conj : det (Fᴴ * Jᴴ * F) = star (det (Fᴴ * J * F)) := by
    rw [← det_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  have hn_conj : det (nᴴ * Jᴴ * n) = star (det (nᴴ * J * n)) := by
    rw [← det_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  -- the change of basis `F = k C` with `C = L F`
  have h_det : det (Fᴴ * Jᴴ * F) = star (L * F).det * (L * F).det * det (kᴴ * Jᴴ * k) := by
    conv_lhs => rw [hFk]
    rw [conjTranspose_mul, show (L * F)ᴴ * kᴴ * Jᴴ * (k * (L * F)) =
      (L * F)ᴴ * (kᴴ * Jᴴ * k) * (L * F) by simp only [Matrix.mul_assoc], det_mul, det_mul,
      det_conjTranspose]
    ring
  calc genIndex E (det (Fᴴ * J * F))
    _ = genIndex E (det (Fᴴ * Jᴴ * F)) := by rw [hF_conj, genIndex_star]
    _ = genIndex E (det (nᴴ * Jᴴ * n)) * genIndex E (L * F).det ^ 2 := by
      rw [h_det, hk_det]
      simp only [map_mul, genIndex_star, hc hJt_int hJ't_int]
      ring
    _ = _ := by
      rw [hn_conj, genIndex_star, relIndex_comap_mulVecLin_eq_genIndex_det (hk hJ't_int)
        (hL hJt_int) hF_int hFk (isUnit_det hFk hF)]

end NumberField.IsCMField
