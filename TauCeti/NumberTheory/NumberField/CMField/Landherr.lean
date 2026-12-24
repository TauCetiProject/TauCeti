/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.Valuation.Pair.Star
import TauCeti.NumberTheory.NumberField.CMField.HasseRepresentation
import TauCeti.LinearAlgebra.Matrix.Hermitian.Diagonalization

/-!
# Landherr's theorem in matrix form

Let `E` be a CM field and `J` a hermitian matrix over `E`. If `X* J X = diag(d)` for `d_i ∈ E` and
a matrix `X` over `𝔸_∞ × 𝔸_f`, not necessarily square, then `A* J A = diag(d)` for a matrix `A` over
`E`. The `d_i` are self-adjoint, and the columns of `A` at which `d_i = 0` can be taken to be `0`.
For the others, one column at a time, the Hasse principle for representing `1`
(`NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one`) gives a rational `w` with
`w* J w = d_j`, and an adelic shear of `X` frames the orthogonal complement of `w`. Its
coefficients `a` and `b = 1 + σ a` satisfy `d_j conj a * a = d_j⁻¹ conj b * b`: they come from an
equal-norm pair `conj a₀ * a₀ = conj b * b` with `b = 1 + σ d_j⁻¹ a₀`, through `a = d_j⁻¹ a₀`. The
equal-norm pairs come from the valuation pairs of both adelic components
(`Subring.IsValuationPair.exists_one_add_mul_eq_and_star_mul_self_eq`).

After a rational diagonalisation
(`Matrix.IsHermitian.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal`), the same holds for
every matrix over `E` in place of `diag(d)`. None of these matrices has to be invertible.

## Main results

* `NumberField.IsCMField.exists_conjTranspose_mul_mul_eq`: **Landherr's theorem in matrix form**:
  if `X* J X = J'` over the adeles for matrices `J`, `J'` over `E` with `J` hermitian, then
  `A* J A = J'` for a matrix `A` over `E`; `J'` may have a different size from `J`. When the sizes
  agree and `J'` is invertible, so is `A`, and `J` and `J'` are congruent over `E`.

## Provenance

Adapted from `New.Core.conjTranspose_one_add_mul_mul_self`,
`New.Core.exists_gram_eq_gram_compl_add_single` and `New.Core.exists_rat_frame_of_adelic` in
[grh-lean’s Landherr file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC), where the field contains a primitive `5040`-th root of
unity.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

section Core

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- If `u* u = 1`, and `u` and `u*` are eigenvectors of `D` with eigenvalue `c`, then shearing by
`1 + u ρ` adds `c (u ρ + (u ρ)* + ρ* ρ)` to `D`. -/
private theorem conjTranspose_one_add_mul_mul_self {R : Type*} [CommRing R] [StarRing R] {c : R}
    {D : Matrix n n R} {u : Matrix n Unit R} (hu : uᴴ * u = 1) (h_column : D * u = c • u)
    (h_row : uᴴ * D = c • uᴴ) (ρ : Matrix Unit n R) :
    (1 + u * ρ)ᴴ * D * (1 + u * ρ) = D + c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) := by
  simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D u,
    ← Matrix.mul_assoc uᴴ u, h_column, h_row, hu]
  abel

variable {E : Type*} [Field E] [StarRing E]

omit [DecidableEq n] [Fintype m] in
/-- Let `J` be hermitian, `w* (e⁻¹ J) w = 1` for some `e ∈ E`, and `J'` the projection of `J` to
the orthogonal complement of `w`. For every `A` there is `A'`, namely `A` with its columns projected
to that complement and `w` added to column `j`, with `A'* J A' = A* J' A + e eⱼ eⱼᵀ`. -/
private theorem exists_gram_eq_gram_compl_add_single {J : Matrix n n E} (hJ : Jᴴ = J) {e : E}
    {w : Matrix n Unit E} (hw : wᴴ * (e⁻¹ • J) * w = 1) (A : Matrix n m E) (j : m) :
    ∃ A' : Matrix n m E,
      A'ᴴ * J * A' = Aᴴ * (J - e⁻¹ • J * w * wᴴ * J) * A + single j j e := by
  -- `e` is nonzero, as `hw` fails for `e⁻¹ = 0`, and self-adjoint, as `w* J w = e` is.
  have he : e ≠ 0 := by
    rintro rfl
    simpa using congrFun₂ hw () ()
  let J' : Matrix n n E := J - e⁻¹ • J * w * wᴴ * J
  let β : Matrix Unit m E := -e⁻¹ • wᴴ * J * A + single () j 1
  have hw_norm : wᴴ * J * w = e • 1 := by
    rw [← hw, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ he, one_smul]
  have he_star : star e = e := by
    have h := congrFun₂ (congrArg conjTranspose hw_norm) () ()
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ, ← Matrix.mul_assoc,
      hw_norm] at h
    simpa using h.symm
  have hJ'_w : J' * w = 0 := by
    simp [J', Matrix.sub_mul, Matrix.mul_assoc, hw_norm, smul_smul, he]
  have hw_J' : wᴴ * J' = 0 := by
    simp [J', Matrix.mul_sub, ← Matrix.mul_assoc, hw_norm, smul_smul, he]
  have h_pair : wᴴ * J * (A + w * β) = e • single () j 1 := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hw_norm, β, smul_smul, he]
  refine ⟨A + w * β, ?_⟩
  calc _ = (A + w * β)ᴴ * J' * (A + w * β) +
          e⁻¹ • ((wᴴ * J * (A + w * β))ᴴ * (wᴴ * J * (A + w * β))) := by
        simp [J', hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Aᴴ * J' * A + single j j e := by
        simp [h_pair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hJ'_w, hw_J', he, he_star,
          ← Matrix.mul_assoc J' w]

variable {R : Type*} [CommRing R] [StarRing R] [Algebra E R] [StarModule E R]

/-- If every `σ : R` admits `a₀` and `b₀ = 1 + σ a₀` of the same norm, then for nonzero
self-adjoint `e ∈ E` every `σ` admits `a` and `b = 1 + σ a` with `e a* a = e⁻¹ b* b`, namely
`a = e⁻¹ a₀` for `a₀` and `b₀ = 1 + σ e⁻¹ a₀` of the same norm. -/
private theorem exists_one_add_mul_eq_and_smul_star_mul_self_eq
    (hnorm : ∀ σ : R, ∃ a b : R, 1 + σ * a = b ∧ star a * a = star b * b) {e : E}
    (he_star : star e = e) (he : e ≠ 0) (σ : Matrix Unit Unit R) :
    ∃ a b : Matrix Unit Unit R, 1 + σ * a = b ∧
      algebraMap E R e • (aᴴ * a) = algebraMap E R e⁻¹ • (bᴴ * b) := by
  obtain ⟨a₀, b₀, hb₀, hn₀⟩ := hnorm (σ () () * algebraMap E R e⁻¹)
  have hce : algebraMap E R e⁻¹ * algebraMap E R e = 1 := by
    rw [← map_mul, inv_mul_cancel₀ he, map_one]
  have h₀ : algebraMap E R e * (star (algebraMap E R e⁻¹ * a₀) * (algebraMap E R e⁻¹ * a₀)) =
      algebraMap E R e⁻¹ * (star b₀ * b₀) := by
    rw [star_mul, ← algebraMap_star_comm, star_inv₀, he_star, ← hn₀]
    linear_combination (star a₀ * a₀ * algebraMap E R e⁻¹) * hce
  refine ⟨of fun _ _ ↦ algebraMap E R e⁻¹ * a₀, of fun _ _ ↦ b₀, ?_, ?_⟩ <;> ext ⟨⟩ ⟨⟩
  · simpa [Matrix.mul_apply, mul_assoc] using hb₀
  · simpa [Matrix.mul_apply] using h₀

omit [DecidableEq n] in
/-- **One column of a rational frame from an adelic one.** Let `u = eⱼ`, `e ∈ E` nonzero and
self-adjoint, and `X* J X = D + e u u*` over `R`, where `D u = 0` and `u* D = 0`. Under the
hypotheses of `exists_conjTranspose_mul_mul_eq_sum_single`, there is a rational `w` with
`w* (e⁻¹ J) w = 1` and an `X'` over `R` with `X'* J' X' = D`, for `J'` the projection of `J` to the
orthogonal complement of `w`. -/
private theorem exists_conjTranspose_mul_compl_mul_eq
    (hrep : ∀ K : Matrix n n E, Kᴴ = K → ∀ z : Matrix n Unit R,
      zᴴ * K.map (algebraMap E R) * z = 1 → ∃ w : Matrix n Unit E, wᴴ * K * w = 1)
    (hnorm : ∀ σ : R, ∃ a b : R, 1 + σ * a = b ∧ star a * a = star b * b) {e : E}
    (he_star : star e = e) (he : e ≠ 0) {J : Matrix n n E} (hJ : Jᴴ = J) (j : m)
    {D : Matrix m m R} (hD_col : D * single j () (1 : R) = 0)
    (hD_row : (single j () (1 : R))ᴴ * D = 0) {X : Matrix n m R}
    (hX : Xᴴ * J.map (algebraMap E R) * X =
      D + algebraMap E R e • (single j () (1 : R) * (single j () (1 : R))ᴴ)) :
    ∃ w : Matrix n Unit E, wᴴ * (e⁻¹ • J) * w = 1 ∧ ∃ X' : Matrix n m R,
      X'ᴴ * (J - e⁻¹ • J * w * wᴴ * J).map (algebraMap E R) * X' = D := by
  -- Column `j` of `X`, `X u`, has norm `1` for `e⁻¹ J`; so has a rational `w`.
  set u : Matrix m Unit R := single j () (1 : R)
  have hu : uᴴ * u = 1 := by simp [u, ← ext_iff]
  have h_column : (D + algebraMap E R e • (u * uᴴ)) * u = algebraMap E R e • u := by
    simp [Matrix.add_mul, hD_col, Matrix.mul_assoc, hu]
  have h_row : uᴴ * (D + algebraMap E R e • (u * uᴴ)) = algebraMap E R e • uᴴ := by
    simp [Matrix.mul_add, hD_row, ← Matrix.mul_assoc, hu]
  have hce : algebraMap E R e⁻¹ * algebraMap E R e = 1 := by
    rw [← map_mul, inv_mul_cancel₀ he, map_one]
  obtain ⟨w, hw⟩ := hrep (e⁻¹ • J) (by simp [he_star, hJ]) (X * u) <| calc
    _ = algebraMap E R e⁻¹ • (uᴴ * (Xᴴ * J.map (algebraMap E R) * X * u)) := by
        simp [map_smul' _ _ _ (map_mul (algebraMap E R)), Matrix.mul_assoc]
    _ = 1 := by rw [hX, h_column, Matrix.mul_smul, hu, smul_smul, hce, one_smul]
  refine ⟨w, hw, ?_⟩
  -- Shear `X` to `X'`: column `j` becomes `0`, and `a r_i` times `X u` is added to column `i`,
  -- for `r_i` the product of `w` with that column and `a` with `e a* a = e⁻¹ (1 + σ a)* (1 + σ a)`.
  let v : Matrix Unit n R := (wᴴ * J).map (algebraMap E R)
  let r : Matrix Unit m R := v * X * (1 + -u * uᴴ)
  obtain ⟨a, b, hb, h_norm⟩ :=
    exists_one_add_mul_eq_and_smul_star_mul_self_eq hnorm he_star he (v * X * u)
  let ρ : Matrix Unit m R := a * r + -uᴴ
  let X' : Matrix n m R := X + X * u * ρ
  have h_pair : v * X' = b * r := by
    simp [← hb, X', ρ, r, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul]
    abel
  have h_shear : X'ᴴ * J.map (algebraMap E R) * X' = D + algebraMap E R e • (rᴴ * (aᴴ * a) * r) :=
    calc _ = (1 + u * ρ)ᴴ * (D + algebraMap E R e • (u * uᴴ)) * (1 + u * ρ) := by
          rw [← hX]
          simp [X', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = D + algebraMap E R e • (u * uᴴ) + algebraMap E R e • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) :=
          conjTranspose_one_add_mul_mul_self hu h_column h_row ρ
      _ = _ := by
          simp [ρ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          abel
  -- Projecting `J` to the complement of `w` subtracts `e⁻¹ r* b* b r = e r* a* a r`.
  refine ⟨X', ?_⟩
  calc _ = X'ᴴ * J.map (algebraMap E R) * X' - algebraMap E R e⁻¹ • ((v * X')ᴴ * (v * X')) := by
        simp [v, hJ, ← conjTranspose_map (algebraMap E R) algebraMap_star_comm,
          Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
          map_smul' _ _ _ (map_mul (algebraMap E R))]
    _ = _ := by
        have hbr : (b * r)ᴴ * (b * r) = rᴴ * (bᴴ * b) * r := by simp [Matrix.mul_assoc]
        rw [h_shear, h_pair, hbr, ← Matrix.smul_mul (algebraMap E R e⁻¹),
          ← Matrix.mul_smul rᴴ (algebraMap E R e⁻¹), ← h_norm, Matrix.mul_smul, Matrix.smul_mul,
          add_sub_cancel_right]

omit [DecidableEq n] [Fintype m] in
/-- **Partial rational frames from adelic ones**, over a ring `R` into which `E` maps, assuming
that a hermitian matrix representing `1` over `R` represents `1` over `E`, and that every `σ : R`
admits `a` and `b = 1 + σ a` of the same norm. Let `d` be a family of self-adjoint elements of `E`,
with `d_i ≠ 0` for `i ∈ t`. If `X* J X = Σ_{i ∈ t} d_i eᵢ eᵢᵀ` over `R`, then
`A* J A = Σ_{i ∈ t} d_i eᵢ eᵢᵀ` for a matrix `A` over `E`. -/
private theorem exists_conjTranspose_mul_mul_eq_sum_single [Finite m]
    (hrep : ∀ K : Matrix n n E, Kᴴ = K → ∀ z : Matrix n Unit R,
      zᴴ * K.map (algebraMap E R) * z = 1 → ∃ w : Matrix n Unit E, wᴴ * K * w = 1)
    (hnorm : ∀ σ : R, ∃ a b : R, 1 + σ * a = b ∧ star a * a = star b * b) {d : m → E}
    (hd_star : ∀ i, star (d i) = d i) (t : Finset m) (hd : ∀ i ∈ t, d i ≠ 0)
    {J : Matrix n n E} {X : Matrix n m R} (hJ : Jᴴ = J)
    (hX : Xᴴ * J.map (algebraMap E R) * X = ∑ i ∈ t, single i i (algebraMap E R (d i))) :
    ∃ A : Matrix n m E, Aᴴ * J * A = ∑ i ∈ t, single i i (d i) := by
  have := Fintype.ofFinite m
  induction t using Finset.induction generalizing J X with
  | empty => exact ⟨0, by simp⟩
  | insert j t hj ih =>
    -- Split off the column `j`, then frame the rest by induction.
    have hD_col : (∑ i ∈ t, single i i (algebraMap E R (d i))) * single j () (1 : R) = 0 := by
      rw [Matrix.sum_mul]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [ne_of_mem_of_not_mem hi hj]
    have hD_row : (single j () (1 : R))ᴴ * ∑ i ∈ t, single i i (algebraMap E R (d i)) = 0 := by
      rw [conjTranspose_single, Matrix.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦ by simp [(ne_of_mem_of_not_mem hi hj).symm]
    obtain ⟨w, hw, X', hX'⟩ := exists_conjTranspose_mul_compl_mul_eq hrep hnorm (hd_star j)
      (hd j (Finset.mem_insert_self j t)) hJ j hD_col hD_row (by
        rw [hX, Finset.sum_insert hj, add_comm]
        simp [Algebra.algebraMap_eq_smul_one])
    obtain ⟨A, hA⟩ := ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
      (by simp [hd_star, hJ, Matrix.mul_assoc]) hX'
    rw [Finset.sum_insert hj, add_comm, ← hA]
    exact exists_gram_eq_gram_compl_add_single hJ hw A j

end Core

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Over the adeles `𝔸_∞ × 𝔸_f` of a CM field, for every `σ` there are `a` and `b = 1 + σ a` with
`conj a * a = conj b * b`: both components have a valuation pair and `2` is a unit. -/
private theorem exists_one_add_mul_eq_and_star_mul_self_eq_adele
    (σ : InfiniteAdeleRing E × 𝔸ᶠ[E]) :
    ∃ a b, 1 + σ * a = b ∧ star a * a = star b * b := by
  have h2 : IsUnit (2 : InfiniteAdeleRing E × 𝔸ᶠ[E]) := by
    simpa only [map_ofNat] using
      (two_ne_zero (α := E)).isUnit.map (algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E]))
  obtain ⟨a₁, b₁, h₁, n₁⟩ :=
    Subring.IsValuationPair.exists_one_add_mul_eq_and_star_mul_self_eq (A := InfiniteAdeleRing E)
      (Subring.IsValuationPair.pi fun _ ↦ Subring.isValuationPair_top) (h2.map (RingHom.fst _ _))
      σ.1
  obtain ⟨a₂, b₂, h₂, n₂⟩ :=
    Subring.IsValuationPair.exists_one_add_mul_eq_and_star_mul_self_eq
      (FiniteAdeleRing.isValuationPair_integralAdeles (𝓞 E) E) (h2.map (RingHom.snd _ _)) σ.2
  exact ⟨(a₁, a₂), (b₁, b₂), Prod.ext h₁ h₂, Prod.ext n₁ n₂⟩

omit [DecidableEq n] [Fintype m] in
/-- **A hermitian matrix adelically equivalent to `diag(d)` is rationally equivalent to it.** Let
`E` be a CM field, `J` a hermitian matrix over `E` and `d` a family of elements of `E`, some of
which may be zero. If `X* J X = diag(d)` for a matrix `X` over the adeles `𝔸_∞ × 𝔸_f` of `E`, then
`A* J A = diag(d)` for a matrix `A` over `E`. -/
private theorem exists_conjTranspose_mul_mul_eq_diagonal [Finite m] {d : m → E}
    {J : Matrix n n E} (hJ : J.IsHermitian) {X : Matrix n m (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X = diagonal fun i ↦ algebraMap E _ (d i)) :
    ∃ A : Matrix n m E, Aᴴ * J * A = diagonal d := by
  classical
  have := Fintype.ofFinite m
  let R := InfiniteAdeleRing E × 𝔸ᶠ[E]
  -- The `d_i` are self-adjoint, as `X* J X` is hermitian.
  have hd_star (i : m) : star (d i) = d i := by
    have h := isHermitian_conjTranspose_mul_mul X (hJ.map (algebraMap E R) algebraMap_star_comm)
    rw [hX, isHermitian_diagonal_iff] at h
    exact (algebraMap E R).injective ((algebraMap_star_comm _).trans (h i).star_eq)
  -- A hermitian matrix that represents `1` over the adeles represents `1` over `E`.
  have hrep (K : Matrix n n E) (hK : Kᴴ = K) (z : Matrix n Unit R)
      (hz : zᴴ * K.map (algebraMap E R) * z = 1) : ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by
    have hz' : replicateCol Unit (fun i ↦ z i ()) = z := Matrix.ext fun _ _ ↦ rfl
    rw [← hz', conjTranspose_replicateCol_mul_mul_replicateCol] at hz
    obtain ⟨u, hu⟩ := exists_star_dotProduct_mulVec_eq_one hK (by simpa using congrFun₂ hz () ())
    exact ⟨replicateCol Unit u, by
      rw [conjTranspose_replicateCol_mul_mul_replicateCol, hu, one_smul]⟩
  -- Only the columns with `d_i ≠ 0` contribute to `diag(d)`.
  have hsum {S : Type _} [Semiring S] (f : E →+* S) :
      ∑ i with d i ≠ 0, single i i (f (d i)) = diagonal fun i ↦ f (d i) := by
    rw [← sum_single_eq_diagonal]
    exact Finset.sum_filter_of_ne fun i _ h hi ↦ h (by simp [hi])
  obtain ⟨A, hA⟩ := exists_conjTranspose_mul_mul_eq_sum_single hrep
    exists_one_add_mul_eq_and_star_mul_self_eq_adele hd_star {i | d i ≠ 0} (by simp) hJ
    (hX.trans (hsum (algebraMap E R)).symm)
  exact ⟨A, hA.trans (hsum (RingHom.id E))⟩

omit [DecidableEq n] [DecidableEq m] [Fintype m] in
/-- **Landherr's theorem in matrix form.** Let `J` and `J'` be square matrices over a CM
field `E`, possibly singular and of different sizes, with `J` hermitian. If `X* J X = J'` for a
matrix `X` over the adeles `𝔸_∞ × 𝔸_f` of `E`, then `A* J A = J'` for a matrix `A` over `E`: a form
represented by `J` over the adeles is represented by `J` over `E`. If `J` and `J'` have the same
size and `J'` is invertible, then so is `A`; if `J'` is also hermitian, then `J` is automatically
hermitian, by `TauCeti.isHermitian_of_star_mul_map_mul_eq`. -/
theorem exists_conjTranspose_mul_mul_eq [Finite m] {J : Matrix n n E} {J' : Matrix m m E}
    (hJ : J.IsHermitian) {X : Matrix n m (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X = J'.map (algebraMap E _)) :
    ∃ A : Matrix n m E, Aᴴ * J * A = J' := by
  classical
  have := Fintype.ofFinite m
  let R := InfiniteAdeleRing E × 𝔸ᶠ[E]
  have hJ' : J'.IsHermitian := by
    refine (isHermitian_map_iff (f := algebraMap E R) algebraMap_star_comm
      (algebraMap E R).injective).1 ?_
    rw [← hX]
    exact isHermitian_conjTranspose_mul_mul X (hJ.map (algebraMap E R) algebraMap_star_comm)
  -- A rational diagonalisation `B* J' B = diag(d)` of `J'`.
  obtain ⟨B, hB, d, hBd⟩ := hJ'.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  -- `X B` carries `J` to `diag(d)` over the adeles, hence some `A` does over `E`.
  have hBd' : (B.map (algebraMap E R))ᴴ * J'.map (algebraMap E R) * B.map (algebraMap E R) =
      diagonal fun i ↦ algebraMap E R (d i) := by
    rw [← conjTranspose_map _ algebraMap_star_comm, ← Matrix.map_mul, ← Matrix.map_mul, hBd,
      diagonal_map (map_zero _)]
  obtain ⟨A, hA⟩ := exists_conjTranspose_mul_mul_eq_diagonal (d := d) hJ
    (X := X * B.map (algebraMap E R)) (by
      rw [← hBd', ← hX, conjTranspose_mul]
      simp only [Matrix.mul_assoc])
  -- `A* J A = diag(d) = B* J' B`, so `A B⁻¹` carries `J` to `J'`.
  lift B to (Matrix m m E)ˣ using hB
  refine ⟨A * (↑B⁻¹ : Matrix m m E), ?_⟩
  rw [← star_eq_conjTranspose] at hBd
  calc _ = (↑B⁻¹ : Matrix m m E)ᴴ * (Aᴴ * J * A) * ↑B⁻¹ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = J' := by
        rw [hA, ← star_eq_conjTranspose, Units.star_inv_mul_eq_of_star_mul_mul_eq hBd,
          Units.mul_inv_cancel_right]

end NumberField.IsCMField
