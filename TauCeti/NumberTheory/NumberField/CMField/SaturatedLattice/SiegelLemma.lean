/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Minkowski.Reduction
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SaturatedLattice.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Orthogonal.Basis
import TauCeti.LinearAlgebra.Span.Range
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.SaturatedLattice.Orthogonal

/-!
# Siegel's lemma over a CM field

Let `E` be a CM field with `f` infinite places and root discriminant `rd_E`, `𝔸_f` its finite
adeles and `Ô` the integral ones. For `x ∈ E^κ` let `‖x‖² = ∑_i ∑_w w(x_i)²` be the squared
Euclidean length over all infinite places together, and `h(x, y) = ∑_i conj(x_i) y_i` the standard
hermitian form.

First, let `y` be a `κ × s` matrix over `E` with independent columns that are orthogonal for `h`,
`yᴴ y = diag(q)`, and let `a ∈ GL_s(𝔸_f)`. The lattice `L` spanned over `Ô` by the columns of
`y a` has rank `s` and discriminant `d_s(L)` (`NumberField.IsCMField.latticeDiscriminant`). Then
`E^s ∩ a Ô^s` contains a basis `v_1, …, v_s` of `E^s` with
`(∏_j ‖y v_j‖)^(2f) ≤ (f s rd_E)^(f s) · d_s(L)`. This comes from the adelic Minkowski second
theorem (Bombieri–Vaaler).

Second, *Siegel's lemma*: let `H` be a matrix over `𝔸_f` with `Hᴴ H = 1`, so that
`Λ = {x ∈ E^κ : H x ∈ Ô^κ}` lies in the genus of `𝒪_E^κ`, and let `T ⊂ E^κ` be a subspace of
codimension `s`, with `d(T)` the discriminant of its saturated lattice `T ⊗ 𝔸_f ∩ H⁻¹ Ô^κ`. Then
`T` is the common `h`-orthogonal of `s` nonzero vectors `X_1, …, X_s` of `Λ` with
`(∏_i ‖X_i‖)^(2f) ≤ (f s rd_E)^(f s) · d(T)`. The `X_i` are the vectors `y v_j` for an orthogonal
basis `y` of the orthogonal complement `W` of `T`
(`TauCeti.exists_isOrthoᵢ_basis_of_forall_form_swap`), with `a` chosen so that `y a` spans the
saturated lattice of `W`; that lattice has the discriminant of the saturated lattice of `T`
(`NumberField.FiniteAdeleRing.latticeDiscriminant_saturatedLattice_eq_of_orthogonal`).

## Main results

* `exists_linearIndependent_prod_le_mul_latticeDiscriminant_of_conjTranspose_mul_eq_diagonal`:
  the short-vector bound for a lattice with an orthogonal rational frame.
* `exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant`: Siegel's lemma.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/RemainingTerms/SiegelLemma.lean`, declarations
`New.Filling.one_le_ideleAbs_det_mul_sqrt`, `New.Filling.exists_det_ne_zero_prod_frameLength_le`
and `New.Filling.siegel_lemma` (the frame-length formula `New.Filling.frameLength_mkAdelicGL` is
adapted in `Global/Adeles/Minkowski/Reduction.lean`). There the infinite part makes the columns of
`y` orthonormal at each place; here the columns of `y` are orthogonal over `E` and the infinite
part is diagonal. The constant is `8 ^ (f s)` below the source's stated `siegel_lemma` bound, whose
Minkowski constant is relaxed from `2` to `8`, and the field need not contain a primitive root of
unity of order `5040`.

## References

* E. Bombieri and J. Vaaler, *On Siegel's lemma*, Invent. Math. 73 (1983), 11–32, Theorem 3.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField Matrix
open TauCeti TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing NNReal ComplexConjugate

namespace NumberField.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {s : ℕ} {κ : Type*} [Fintype κ]

/-- `|det g|_𝔸 · d_s(L) = 1` for the adelic matrix `g` with finite part `a` and infinite part
`diag (δ i)_∞`, where the ideles `δ i` have finite part `1` and idele norm `∏ w, w (q i)⁻¹`. -/
private theorem ideleNorm_det_mul_latticeDiscriminant {y : Matrix κ (Fin s) E}
    (hy : LinearIndependent E y.col) {q : Fin s → E} (hq : yᴴ * y = diagonal q)
    (a : GL (Fin s) 𝔸ᶠ[E]) {δ : Fin s → IdeleGroup (𝓞 E) E} (hδf : ∀ i, (δ i : 𝔸[E]).2 = 1)
    (hδn : ∀ i, ((ideleNorm (δ i) : ℝ≥0) : ℝ) = ∏ w : InfinitePlace E, (w (q i))⁻¹) :
    ((ideleNorm (GeneralLinearGroup.det ((GeneralLinearGroup.prodEquiv (Fin s) _ _).symm
        (GeneralLinearGroup.diagonal fun i ↦
          (Units.map (MonoidHom.fst _ _) (δ i) : (InfiniteAdeleRing E)ˣ), a) :
          GL (Fin s) 𝔸[E])) : ℝ≥0) : ℝ) *
      latticeDiscriminant s (Submodule.span (integralAdeles (𝓞 E) E)
        (Set.range (y.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin s) (Fin s) 𝔸ᶠ[E])).col)) = 1 := by
  have hw (w : InfinitePlace E) : w (∏ i, q i) = ∏ i, w (q i) := map_prod w.val _ _
  rw [latticeDiscriminant_span_col_eq_genIndex_mul_prod hy, hq, det_diagonal,
    Finset.prod_congr rfl fun w _ ↦ hw w, Finset.prod_comm,
    GeneralLinearGroup.det_prodEquiv_symm_diagGL δ hδf,
    map_mul, map_prod, Units.val_mul, NNReal.coe_mul, coe_ideleNorm_ofFiniteIdele,
    ← GeneralLinearGroup.val_det_apply, ← inv_inv ‖(GeneralLinearGroup.det a : 𝔸ᶠ[E])‖,
    ← genIndex_units_eq_inv_norm, Units.coe_prod, NNReal.coe_prod]
  simp only [hδn, Finset.prod_inv_distrib]
  have := genIndex_units_pos (GeneralLinearGroup.det a)
  have h0 : ∏ i, ∏ w : InfinitePlace E, w (q i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    Finset.prod_ne_zero_iff.2 fun w _ ↦ ne_of_gt <| by
      simpa [hq] using apply_conjTranspose_mul_self_apply_pos (hy.ne_zero i) w
  field_simp

/-- **Short vectors in a lattice with an orthogonal rational frame.** Let `E` be a CM field with
`f` infinite places and root discriminant `rd_E`, let `y` be a `κ × s` matrix over `E` with
independent columns and `yᴴ y = diagonal q`, and let `a ∈ GL_s(𝔸_f)`. Then `E^s ∩ a Ô^s`
contains a basis `v` of `E^s` with `∏_j ‖y v_j‖ ^ (2 f) ≤ (f s rd_E) ^ (f s) · d_s(L)`, where
`‖x‖² = ∑_i ∑_w w(x_i)²` and `L` is the `Ô`-span of the columns of `y a`. -/
theorem exists_linearIndependent_prod_le_mul_latticeDiscriminant_of_conjTranspose_mul_eq_diagonal
    {y : Matrix κ (Fin s) E} (hy : LinearIndependent E y.col) {q : Fin s → E}
    (hq : yᴴ * y = diagonal q) (a : GL (Fin s) 𝔸ᶠ[E]) :
    ∃ v : Fin s → Fin s → E, LinearIndependent E v ∧ (∀ j, v j ∈ a.frameLattice) ∧
      ∏ j, (∑ i, ∑ w : InfinitePlace E, w ((y *ᵥ v j) i) ^ 2) ^ Fintype.card (InfinitePlace E) ≤
        (Fintype.card (InfinitePlace E) * s * rootDiscr E) ^
            (Fintype.card (InfinitePlace E) * s) *
          latticeDiscriminant s (Submodule.span (integralAdeles (𝓞 E) E)
            (Set.range (y.map (algebraMap E 𝔸ᶠ[E]) * (a : Matrix (Fin s) (Fin s) 𝔸ᶠ[E])).col)) := by
  set f := Fintype.card (InfinitePlace E) with hf
  have hq0 (i : Fin s) (w : InfinitePlace E) : 0 < w (q i) := by
    simpa [hq] using apply_conjTranspose_mul_self_apply_pos (hy.ne_zero i) w
  choose δ hδ hδf hδn using fun i ↦ exists_idele_norm_ideleInfiniteCoord_sq_eq
    (K := E) fun w ↦ inv_pos.2 (hq0 i w)
  have hnorm := ideleNorm_det_mul_latticeDiscriminant hy hq a hδf hδn
  -- `g` has finite part `a` and infinite part `diag(δ_i)`, with `|δ_i|_w = w(q_i)^(-1/2)`.
  set d : Fin s → (InfiniteAdeleRing E)ˣ := fun i ↦ Units.map (MonoidHom.fst _ _) (δ i)
  set g : GL (Fin s) 𝔸[E] :=
    (GeneralLinearGroup.prodEquiv (Fin s) _ _).symm (GeneralLinearGroup.diagonal d, a)
  have hd : ∀ i w, ‖(d i : InfiniteAdeleRing E) w‖ ^ 2 = (w (q i))⁻¹ := fun i w ↦ by
    rw [← hδ i w, InfinitePlace.coe_ideleInfiniteCoord, Units.coe_map, MonoidHom.coe_fst]
  -- The length of `c` at `g` is the length of `y c`.
  have hlen (c : Fin s → E) : GeneralLinearGroup.frameLength g c ^ (2 * f) =
      (∑ i, ∑ w : InfinitePlace E, w ((y *ᵥ c) i) ^ 2) ^ f := by
    rw [pow_mul, GeneralLinearGroup.frameLength_prodEquiv_symm_diagGL_sq, Finset.sum_comm (γ := κ)]
    simp only [sum_sq_mulVec_eq_of_conjTranspose_mul_eq_diagonal hq, hd, div_inv_eq_mul, mul_comm]
    rw [Finset.sum_comm]
  -- Minkowski's second theorem for `g`.
  obtain ⟨v, hv, hmem, -, hbound⟩ :=
    GeneralLinearGroup.exists_linearIndependent_ideleNorm_det_mul_prod_frameLength_le_rootDiscr g
  rw [← hf] at hbound
  simp only [hlen] at hbound
  have e := (Fintype.card_fin s).symm
  have ha : GeneralLinearGroup.map (RingHom.snd _ _) g = a :=
    congrArg Prod.snd
      ((GeneralLinearGroup.prodEquiv (Fin s) _ _).apply_symm_apply
        (GeneralLinearGroup.diagonal d, a))
  refine ⟨fun j ↦ v (Fin.cast e j), hv.comp _ (Fin.cast_injective e), fun j ↦ ha ▸ hmem _, ?_⟩
  calc _ = ∏ j, (∑ i, ∑ w : InfinitePlace E, w ((y *ᵥ v j) i) ^ 2) ^ f :=
        Fin.prod_congr' (fun j ↦ (∑ i, ∑ w : InfinitePlace E, w ((y *ᵥ v j) i) ^ 2) ^ f) e
    _ = (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) * latticeDiscriminant s _) *
        ∏ j, (∑ i, ∑ w : InfinitePlace E, w ((y *ᵥ v j) i) ^ 2) ^ f := by rw [hnorm, one_mul]
    _ = latticeDiscriminant s _ * (((ideleNorm (GeneralLinearGroup.det g) : ℝ≥0) : ℝ) *
        ∏ j, (∑ i, ∑ w : InfinitePlace E, w ((y *ᵥ v j) i) ^ 2) ^ f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (latticeDiscriminant_nonneg _)
    _ = _ := by rw [Fintype.card_fin, mul_comm]

/-- A subspace `T ⊂ E^κ` of codimension `s` is the orthogonal, for the standard hermitian form, of
the span of the `s` independent columns of a matrix `y` with diagonal Gram matrix `yᴴ y`. -/
private theorem exists_isDiag_mem_iff_forall_mem_span_col
    {T : Submodule E (κ → E)} (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ y : Matrix κ (Fin s) E, LinearIndependent E y.col ∧ (yᴴ * y).IsDiag ∧
      ∀ z, z ∈ T ↔ ∀ w ∈ Submodule.span E (Set.range y.col), star w ⬝ᵥ z = 0 := by
  classical
  let S := SignedHermitianSpace.standard (starRingEnd E) κ
  have hS (v w : κ → E) : S.form v w = star v ⬝ᵥ w := SignedHermitianSpace.standard_form_apply v w
  have hdim (U : Submodule E (κ → E)) :
      Module.finrank E U + Module.finrank E (U.orthogonalBilin S.form) = Fintype.card κ :=
    (U.finrank_add_finrank_orthogonalBilin (σ := starRingAut) S.separatingLeft).trans
      (Module.finrank_fintype_fun_eq_card E)
  -- An orthogonal basis `b` of the orthogonal complement `W` of `T`.
  set W := T.orthogonalBilin S.form
  obtain rfl : Module.finrank E W = s := Nat.add_left_cancel ((hdim T).trans hs.symm)
  obtain ⟨b, hb⟩ := exists_isOrthoᵢ_basis_of_forall_form_swap
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E) (B := S.form.domRestrict₁₂ W W)
    fun u v ↦ S.form_swap u v
  refine ⟨of fun k j ↦ (b j : κ → E) k, b.linearIndependent_coe_basis, fun i j hij ↦ ?_,
    fun z ↦ ?_⟩
  · -- The entries of `yᴴ y` are the values of the form on the columns of `y`.
    exact (mul_apply' ..).trans ((hS (b i) (b j)).symm.trans (hb hij))
  · -- `T` lies in the orthogonal complement of `W`, and has the same dimension.
    have hT : T = W.orthogonalBilin S.form :=
      Submodule.eq_of_le_of_finrank_eq (fun t ht w hw ↦ by
        rw [S.form_swap, hw t ht, map_zero, smul_zero]) (by have := hdim W; omega)
    have hbW : Submodule.span E (Set.range (of fun k j ↦ (b j : κ → E) k).col) = W :=
      b.span_range_coe
    rw [hbW, hT, Submodule.mem_orthogonalBilin]
    simp only [hS]

/-- **Siegel's lemma** over a CM field `E`, with `f` infinite places and root discriminant
`rd_E`. Let `H` be a `κ × κ` matrix over `𝔸_f` with `Hᴴ H = 1`, so that
`Λ = {x ∈ E^κ : H x ∈ Ô^κ}` is a lattice of the genus of `𝒪_E^κ` with the standard hermitian form
`h(x, y) = ∑ conj(x_k) y_k`. Let `T ⊂ E^κ` be a subspace of codimension `s`, and `d(T)` the
discriminant of its saturated lattice `T ⊗ 𝔸_f ∩ H⁻¹ Ô^κ`. Then `T` is cut out by `s` nonzero
vectors `X_1, …, X_s` of `Λ`, `T = {z : h(X_i, z) = 0 for all i}`, with
`(∏_i ‖X_i‖)^(2f) ≤ (f s rd_E)^(f s) · d(T)`, where `‖x‖² = ∑_k ∑_w w(x_k)²` is the squared
Euclidean length over all infinite places together. -/
theorem exists_mem_iff_forall_star_dotProduct_eq_zero_prod_le_mul_latticeDiscriminant
    [DecidableEq κ] {H : Matrix κ κ 𝔸ᶠ[E]} (hH : Hᴴ * H = 1) {T : Submodule E (κ → E)}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Fin s → κ → E,
      (∀ i, X i ≠ 0 ∧ ∀ k, (H *ᵥ fun j ↦ algebraMap E 𝔸ᶠ[E] (X i j)) k ∈
        integralAdeles (𝓞 E) E) ∧
      (∀ z, z ∈ T ↔ ∀ i, star (X i) ⬝ᵥ z = 0) ∧
      ∏ i, (∑ k, ∑ w : InfinitePlace E, w (X i k) ^ 2) ^ Fintype.card (InfinitePlace E) ≤
        (Fintype.card (InfinitePlace E) * s * rootDiscr E) ^
            (Fintype.card (InfinitePlace E) * s) *
          latticeDiscriminant (Module.finrank E T) (saturatedLattice T H) := by
  -- An orthogonal basis `y` of the orthogonal complement `W` of `T`, which has dimension `s`.
  obtain ⟨y, hy, hdiag, hT⟩ := exists_isDiag_mem_iff_forall_mem_span_col hs
  set W := Submodule.span E (Set.range y.col)
  have hWs : Module.finrank E W = s := by rw [finrank_span_eq_card hy, Fintype.card_fin]
  -- The saturated lattice of `W` is spanned by the columns of `y a`, and its discriminant is that
  -- of `T`.
  obtain ⟨a, ha⟩ := exists_span_col_mul_eq_saturatedLattice hy rfl ⟨Hᴴ, hH⟩
  have hd : latticeDiscriminant s (saturatedLattice W H) =
      latticeDiscriminant (Module.finrank E T) (saturatedLattice T H) := by
    rw [← hWs]
    exact latticeDiscriminant_saturatedLattice_eq_of_orthogonal hH
      (fun w hw t ht ↦ (hT t).1 ht w hw) (by omega)
  -- Short vectors `v j` of `E^s ∩ a Ô^s` for the lengths of the `y v j`.
  obtain ⟨v, hv, hva, hbound⟩ :=
    exists_linearIndependent_prod_le_mul_latticeDiscriminant_of_conjTranspose_mul_eq_diagonal hy
      hdiag.diagonal_diag.symm a
  rw [ha, hd] at hbound
  have hind : LinearIndependent E fun i ↦ y *ᵥ v i := hv.map' y.mulVecLin
    (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 hy))
  refine ⟨fun i ↦ y *ᵥ v i, fun i ↦ ⟨hind.ne_zero i, ?_⟩, fun z ↦ ?_, hbound⟩
  · -- `v i = a c` with `c` integral, so `y v i = (y a) c` lies in the span of the columns of `y a`.
    obtain ⟨c, hc, hvc⟩ := GeneralLinearGroup.mem_frameLattice_iff_exists.1 (hva i)
    refine (mem_saturatedLattice.1 (ha.le (mem_span_col_iff.2 ⟨c, hc, ?_⟩))).2
    rw [← mulVec_mulVec, ← hvc]
    exact (funext fun j ↦ RingHom.map_mulVec _ _ _ j).symm
  · have hX : Submodule.span E (Set.range fun i ↦ y *ᵥ v i) = W :=
      hind.span_range_eq_of_mem_span fun i ↦ by
        rw [← range_mulVecLin]
        exact LinearMap.mem_range_self y.mulVecLin (v i)
    rw [hT, ← hX]
    exact ⟨fun h i ↦ h _ (Submodule.subset_span (Set.mem_range_self i)), fun h w hw ↦
      star_dotProduct_eq_zero_of_mem_span (Set.forall_mem_range.2 h) hw⟩

end NumberField.FiniteAdeleRing
