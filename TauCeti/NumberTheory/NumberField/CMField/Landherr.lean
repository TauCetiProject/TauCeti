/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
import TauCeti.NumberTheory.NumberField.TotallyPositive
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.CMField.SumTwoSquares
import TauCeti.LinearAlgebra.Matrix.RowCol
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.Valuation.Pair.Star
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.HasseRepresentation
import TauCeti.LinearAlgebra.Matrix.Hermitian.Diagonalization

/-!
# A Hasse principle for representing `1` by a hermitian form, and Landherr's theorem

Let `E` be a CM field containing a primitive fourth and a primitive seventh root of unity, and
`K` a hermitian matrix over `E`, not necessarily invertible. If `K` represents `1` over the adeles
of `E`, that is `z* K z = 1` for a vector `z` over `𝔸_∞ × 𝔸_f`, then `K` represents `1` over `E`.

The proof follows Landherr's argument for a binary form. Strong approximation gives a vector `u`
over `E` whose value `p = u* K u` is totally positive, and then a vector `v` whose value
`q = v* K v` is a unit at every finite place where `p` is not. At each finite place of the maximal
totally real subfield `E⁺`, one of `p` and `q` is then a unit, hence a sum of two squares, and the
binary hermitian form `⟨p, u* K v; v* K u, q⟩` represents `1` over `E`.

Landherr's theorem in matrix form follows: if `X* J X = diag(d)` for nonzero self-adjoint `d_i ∈ E`
and a square matrix `X` over `𝔸_∞ × 𝔸_f`, then `A* J A = diag(d)` for a square matrix `A` over
`E`. One column at a time, the Hasse principle gives a rational `w` with `w* J w = d_j`, and an
adelic shear of `X` frames the orthogonal complement of `w`. Its coefficients `a` and
`b = 1 + σ a` satisfy `d_j conj a * a = d_j⁻¹ conj b * b`: they come from an equal-norm pair
`conj a₀ * a₀ = conj b * b` with `b = 1 + σ d_j⁻¹ a₀`, through `a = d_j⁻¹ a₀`. The equal-norm pairs
come from the valuation pairs of both adelic components
(`Subring.IsValuationPair.exists_one_add_mul_eq_and_star_mul_self_eq`).

The Hasse principle for representing `1` holds over every CM field `E : Type`, with a different
proof through the Hasse–Minkowski theorem and the Hasse norm theorem
(`NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one`); with it, the matrix form of
Landherr's theorem holds over every such field, for `diag(d)`
(`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal_of_isSelfAdjoint`) and, after a
rational diagonalisation
(`Matrix.IsHermitian.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal`), for every invertible
hermitian matrix (`NumberField.IsCMField.exists_conjTranspose_mul_mul_eq`). The versions with roots
of unity are kept for CM fields in any universe. The roots of unity make `E / E⁺` unramified at
every finite place (`NumberField.IsCMField.isUnramifiedAt_of_isPrimitiveRoot`), so that at a
finite place of `E⁺` where `p` or `q` is a unit it is a sum of two squares
(`NumberField.IsCMField.exists_sq_add_sq_or_of_isPrimitiveRoot`); at a finite place that ramifies
in `E` a unit need not be a norm from `E`, and this argument does not apply.

## Main results

* `NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one_of_isPrimitiveRoot`: the Hasse
  principle for representing `1`, with roots of unity.
* `NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal`: a matrix that is adelically
  equivalent to `diag(s)` is rationally equivalent to it.
* `NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal_of_isSelfAdjoint`: the same over
  every CM field `E : Type`, for `diag(d)` with `d` nonzero and self-adjoint.
* `NumberField.IsCMField.exists_conjTranspose_mul_mul_eq`: **Landherr's theorem in matrix form**
  over every CM field `E : Type`: invertible hermitian matrices congruent over the adeles are
  congruent over `E`.

## Provenance

Adapted from `New.Core.exists_form_eq_one`, `New.Core.conjTranspose_one_add_mul_mul_self`,
`New.Core.exists_gram_eq_gram_compl_add_single` and `New.Core.exists_rat_frame_of_adelic` in
[grh-lean’s Landherr file at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Landherr.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC). The strong approximation step and the
sum-of-two-squares step are `NumberField.IsCMField.CompletionsAt.exists_re_pos_and_valuation_eq_one`
and `IsPrimitiveRoot.exists_hermitian_eq_one`.

## References

* W. Landherr, *Äquivalenz Hermitescher Formen über einem beliebigen algebraischen Zahlkörper*,
  Abh. Math. Sem. Univ. Hamburg 11 (1936), 245–248.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

section Core

variable {n : Type*} [Fintype n] [DecidableEq n]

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

/-- Let `J` be hermitian, `e* = e` nonzero, `w* (e⁻¹ J) w = 1`, and `J'` the projection of `J` to
the orthogonal complement of `w`. For every `A` there is `A'`, namely `A` with its columns projected
to that complement and `w` added to column `j`, with `A'* J A' = A* J' A + e eⱼ eⱼᵀ`. -/
private theorem exists_gram_eq_gram_compl_add_single {J : Matrix n n E} (hJ : Jᴴ = J) {e : E}
    (he_star : star e = e) (he : e ≠ 0) {w : Matrix n Unit E} (hw : wᴴ * (e⁻¹ • J) * w = 1)
    (A : Matrix n n E) (j : n) :
    ∃ A' : Matrix n n E,
      A'ᴴ * J * A' = Aᴴ * (J - e⁻¹ • J * w * wᴴ * J) * A + single j j e := by
  let J' : Matrix n n E := J - e⁻¹ • J * w * wᴴ * J
  let β : Matrix Unit n E := -e⁻¹ • wᴴ * J * A + single () j 1
  have hw_norm : wᴴ * J * w = e • 1 := by
    rw [← hw, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ he, one_smul]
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

/-- **One column of a rational frame from an adelic one.** Let `u = eⱼ`, `e ∈ E` nonzero and
self-adjoint, and `X* J X = D + e u u*` over `R`, where `D u = 0` and `u* D = 0`. Under the
hypotheses of `exists_conjTranspose_mul_mul_eq_sum_single`, there is a rational `w` with
`w* (e⁻¹ J) w = 1` and an `X'` over `R` with `X'* J' X' = D`, for `J'` the projection of `J` to the
orthogonal complement of `w`. -/
private theorem exists_conjTranspose_mul_compl_mul_eq
    (hrep : ∀ K : Matrix n n E, Kᴴ = K → ∀ z : Matrix n Unit R,
      zᴴ * K.map (algebraMap E R) * z = 1 → ∃ w : Matrix n Unit E, wᴴ * K * w = 1)
    (hnorm : ∀ σ : R, ∃ a b : R, 1 + σ * a = b ∧ star a * a = star b * b) {e : E}
    (he_star : star e = e) (he : e ≠ 0) {J : Matrix n n E} (hJ : Jᴴ = J) (j : n)
    {D : Matrix n n R} (hD_col : D * single j () (1 : R) = 0)
    (hD_row : (single j () (1 : R))ᴴ * D = 0) {X : Matrix n n R}
    (hX : Xᴴ * J.map (algebraMap E R) * X =
      D + algebraMap E R e • (single j () (1 : R) * (single j () (1 : R))ᴴ)) :
    ∃ w : Matrix n Unit E, wᴴ * (e⁻¹ • J) * w = 1 ∧ ∃ X' : Matrix n n R,
      X'ᴴ * (J - e⁻¹ • J * w * wᴴ * J).map (algebraMap E R) * X' = D := by
  -- Column `j` of `X`, `X u`, has norm `1` for `e⁻¹ J`; so has a rational `w`.
  set u : Matrix n Unit R := single j () (1 : R)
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
  let r : Matrix Unit n R := v * X * (1 + -u * uᴴ)
  obtain ⟨a, b, hb, h_norm⟩ :=
    exists_one_add_mul_eq_and_smul_star_mul_self_eq hnorm he_star he (v * X * u)
  let ρ : Matrix Unit n R := a * r + -uᴴ
  let X' : Matrix n n R := X + X * u * ρ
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

/-- **Partial rational frames from adelic ones**, over a ring `R` into which `E` maps, assuming
that a hermitian matrix representing `1` over `R` represents `1` over `E`, and that every `σ : R`
admits `a` and `b = 1 + σ a` of the same norm. Let `d` be a family of nonzero self-adjoint
elements of `E`. If `X* J X = Σ_{i ∈ t} d_i eᵢ eᵢᵀ` over `R`, then `A* J A = Σ_{i ∈ t} d_i eᵢ eᵢᵀ`
for a matrix `A` over `E`. -/
private theorem exists_conjTranspose_mul_mul_eq_sum_single
    (hrep : ∀ K : Matrix n n E, Kᴴ = K → ∀ z : Matrix n Unit R,
      zᴴ * K.map (algebraMap E R) * z = 1 → ∃ w : Matrix n Unit E, wᴴ * K * w = 1)
    (hnorm : ∀ σ : R, ∃ a b : R, 1 + σ * a = b ∧ star a * a = star b * b) {d : n → E}
    (hd_star : ∀ i, star (d i) = d i) (hd : ∀ i, d i ≠ 0)
    (t : Finset n) {J : Matrix n n E} {X : Matrix n n R} (hJ : Jᴴ = J)
    (hX : Xᴴ * J.map (algebraMap E R) * X = ∑ i ∈ t, single i i (algebraMap E R (d i))) :
    ∃ A : Matrix n n E, Aᴴ * J * A = ∑ i ∈ t, single i i (d i) := by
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
    obtain ⟨w, hw, X', hX'⟩ := exists_conjTranspose_mul_compl_mul_eq hrep hnorm (hd_star j) (hd j)
      hJ j hD_col hD_row (by
        rw [hX, Finset.sum_insert hj, add_comm]
        simp [Algebra.algebraMap_eq_smul_one])
    obtain ⟨A, hA⟩ := ih (by simp [hd_star, hJ, Matrix.mul_assoc]) hX'
    rw [Finset.sum_insert hj, add_comm, ← hA]
    exact exists_gram_eq_gram_compl_add_single hJ (hd_star j) (hd j) hw A j

end Core

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- **The Hasse principle for representing `1`.** Let `E` be a CM field containing a primitive
fourth and a primitive seventh root of unity, and `K` a hermitian matrix over `E`, not necessarily
invertible. If `z* K z = 1` for a vector `z` over the adeles `𝔸_∞ × 𝔸_f` of `E`, then `u* K u = 1`
for a vector `u` over `E`. -/
theorem exists_star_dotProduct_mulVec_eq_one_of_isPrimitiveRoot {ζ₄ ζ₇ : E}
    (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7) {n : Type*} [Fintype n]
    {K : Matrix n n E} (hK : K.IsHermitian)
    {z : n → InfiniteAdeleRing E × 𝔸ᶠ[E]} (hz : star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1) :
    ∃ u : n → E, star u ⬝ᵥ K *ᵥ u = 1 := by
  let f (x y : n → E) : E := star x ⬝ᵥ K *ᵥ y
  have hf_star (x y : n → E) : star (f x y) = f y x := hK.star_dotProduct_mulVec_comm x y
  have hreal (x : n → E) : f x x ∈ E⁺ :=
    (complexConj_eq_self_iff E (f x x)).1 (by rw [← star_eq_complexConj, hf_star])
  -- A value `p` of `K` over `E` that is totally positive.
  obtain ⟨u, hu_pos, -⟩ := CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele ∅ K hz
  let p : E⁺ := ⟨f u u, hreal u⟩
  have hp : IsTotallyPositive p := IsTotallyPositive.of_forall_re_pos (L := E) hu_pos
  have hp0 : f u u ≠ 0 := fun h ↦ by
    simpa [f, h] using hu_pos (Classical.arbitrary _)
  -- A value `q` of `K` over `E` that is a unit wherever `p` is not.
  let S : Finset (HeightOneSpectrum (𝓞 E)) := (finite_setOfPred_valuation_ne_one hp0).toFinset
  obtain ⟨v, -, hv⟩ := CompletionsAt.exists_re_pos_and_valuation_eq_one_of_adele S K hz
  let q : E⁺ := ⟨f v v, hreal v⟩
  have hpq (P : HeightOneSpectrum (𝓞 E⁺)) : P.valuation E⁺ p = 1 ∨ P.valuation E⁺ q = 1 := by
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P.asIdeal
    let w : HeightOneSpectrum (𝓞 E) :=
      ⟨Q, hQ.isPrime, Ideal.ne_bot_of_mem_primesOver P.ne_bot ⟨hQ.isPrime, hQP⟩⟩
    have : w.asIdeal.LiesOver P.asIdeal := hQP
    by_cases hw : w.valuation E (f u u) = 1
    · exact .inl ((valuation_algebraMap_eq_one_iff_of_liesOver P w p).1 hw)
    · refine .inr ((valuation_algebraMap_eq_one_iff_of_liesOver P w q).1 (hv w (.inl ?_)))
      simpa [S] using hw
  -- The binary form `⟨p, f u v; f v u, q⟩` represents `1`.
  obtain ⟨x, y, hxy⟩ :=
    h₄.exists_hermitian_eq_one (f u v) hp (exists_sq_add_sq_or_of_isPrimitiveRoot h₄ h₇ hpq)
  refine ⟨x • u + y • v, ?_⟩
  have hexp : f (x • u + y • v) (x • u + y • v) = star x * x * f u u + star x * y * f u v +
      star y * x * star (f u v) + star y * y * f v v := by
    rw [hf_star]
    simp only [f, star_add, star_smul, add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  simp only [star_eq_complexConj] at hexp
  exact hexp.trans hxy

variable {n : Type*} [Fintype n] [DecidableEq n]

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

/-- **A matrix adelically equivalent to `diag(d)` is rationally equivalent to it**, for a CM field
over whose adeles a hermitian matrix represents `1` only if it does over `E` (the hypothesis
`hrep`). Here `d` is a family of nonzero self-adjoint elements of `E`. -/
private theorem exists_conjTranspose_mul_mul_eq_diagonal_of_forall
    (hrep : ∀ K : Matrix n n E, K.IsHermitian → ∀ z : n → InfiniteAdeleRing E × 𝔸ᶠ[E],
      star z ⬝ᵥ K.map (algebraMap E _) *ᵥ z = 1 → ∃ u : n → E, star u ⬝ᵥ K *ᵥ u = 1)
    {d : n → E} (hd_star : ∀ i, star (d i) = d i) (hd : ∀ i, d i ≠ 0) {J : Matrix n n E}
    {X : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X = diagonal fun i ↦ algebraMap E _ (d i)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = diagonal d := by
  -- `J` is hermitian: `X` is invertible, and `diag(d)` is hermitian.
  have hdu : IsUnit (diagonal fun i ↦ algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E]) (d i)) :=
    isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ (hd i).isUnit.map _)
  have hXu : IsUnit X := isUnit_of_mul_isUnit_right (hX ▸ hdu)
  have hJ : J.IsHermitian := (isHermitian_map_iff (fun x ↦ algebraMap_star_comm x)
    (algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E])).injective).1
    (hXu.isSelfAdjoint_conjugate_iff'.1 (by
      rw [star_eq_conjTranspose, hX]
      exact isHermitian_diagonal_of_self_adjoint _
        (funext fun i ↦ by rw [Pi.star_apply, ← algebraMap_star_comm, hd_star])))
  have hrep' (K : Matrix n n E) (hK : Kᴴ = K) (z : Matrix n Unit (InfiniteAdeleRing E × 𝔸ᶠ[E]))
      (hz : zᴴ * K.map (algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E])) * z = 1) :
      ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by
    have hz' : replicateCol Unit (fun i ↦ z i ()) = z := Matrix.ext fun _ _ ↦ rfl
    rw [← hz', conjTranspose_replicateCol_mul_mul_replicateCol] at hz
    obtain ⟨u, hu⟩ := hrep K hK _ (by simpa using congrFun₂ hz () ())
    exact ⟨replicateCol Unit u, by
      rw [conjTranspose_replicateCol_mul_mul_replicateCol, hu, one_smul]⟩
  simpa [← sum_single_eq_diagonal] using exists_conjTranspose_mul_mul_eq_sum_single hrep'
    exists_one_add_mul_eq_and_star_mul_self_eq_adele hd_star hd Finset.univ hJ
    (by simpa [← sum_single_eq_diagonal] using hX)

/-- **A matrix adelically equivalent to `diag(s)` is rationally equivalent to it.** Let `E` be a
CM field containing a primitive fourth and a primitive seventh root of unity, `J` a square matrix
over `E` and `s` a sign vector. If `X* J X = diag(s)` for a square matrix `X` over the adeles
`𝔸_∞ × 𝔸_f` of `E`, then `A* J A = diag(s)` for a square matrix `A` over `E`. -/
theorem exists_conjTranspose_mul_mul_eq_diagonal {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (s : n → ℤˣ) {J : Matrix n n E}
    {X : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X =
      diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E × 𝔸ᶠ[E])) :
    ∃ A : Matrix n n E, Aᴴ * J * A = diagonal fun i ↦ ((s i : ℤ) : E) :=
  exists_conjTranspose_mul_mul_eq_diagonal_of_forall
    (fun _ hK _ hz ↦ exists_star_dotProduct_mulVec_eq_one_of_isPrimitiveRoot h₄ h₇ hK hz)
    (fun i ↦ star_intCast _) (fun i ↦ Int.cast_ne_zero.2 (s i).ne_zero) (by simpa using hX)

end NumberField.IsCMField

namespace NumberField.IsCMField

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **A matrix adelically equivalent to `diag(d)` is rationally equivalent to it**, over every CM
field `E : Type`. Let `J` be a square matrix over `E` and `d` a family of nonzero self-adjoint
elements of `E`. If `X* J X = diag(d)` for a square matrix `X`
over the adeles `𝔸_∞ × 𝔸_f` of `E`, then `A* J A = diag(d)` for a square matrix `A` over `E`. -/
theorem exists_conjTranspose_mul_mul_eq_diagonal_of_isSelfAdjoint {d : n → E}
    (hd_star : ∀ i, star (d i) = d i) (hd : ∀ i, d i ≠ 0) {J : Matrix n n E}
    {X : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X = diagonal fun i ↦ algebraMap E _ (d i)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = diagonal d :=
  exists_conjTranspose_mul_mul_eq_diagonal_of_forall
    (fun _ hK _ hz ↦ exists_star_dotProduct_mulVec_eq_one hK hz) hd_star hd hX

/-- **Landherr's theorem in matrix form**, over every CM field `E : Type`: invertible hermitian
matrices that are congruent over the adeles are congruent over `E`. If `X* J X = J'` for a square
matrix `X` over the adeles `𝔸_∞ × 𝔸_f` of `E`, with `J'` hermitian and invertible, then
`A* J A = J'` for a square matrix `A` over `E`. For CM fields in other universes, see
`exists_conjTranspose_mul_mul_eq_diagonal`. -/
theorem exists_conjTranspose_mul_mul_eq {J J' : Matrix n n E} (hJ' : J'.IsHermitian)
    (hu : IsUnit J') {X : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X = J'.map (algebraMap E _)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = J' := by
  let R := InfiniteAdeleRing E × 𝔸ᶠ[E]
  -- A rational diagonalisation `B* J' B = diag(d)` of `J'`.
  obtain ⟨B, hB, d, hBd⟩ := hJ'.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
  have hdu : IsUnit (diagonal d) := by
    rw [← hBd, ← star_eq_conjTranspose]
    exact (hB.star.mul hu).mul hB
  have hd (i : n) : d i ≠ 0 := ((Pi.isUnit_iff.1 (isUnit_diagonal.1 hdu)) i).ne_zero
  have hdh : (diagonal d).IsHermitian := by
    rw [← hBd]
    exact isHermitian_conjTranspose_mul_mul B hJ'
  have hd_star (i : n) : star (d i) = d i := (isHermitian_diagonal_iff.1 hdh i).star_eq
  -- `X B` carries `J` to `diag(d)` over the adeles, hence some `A` does over `E`.
  have hBd' : (B.map (algebraMap E R))ᴴ * J'.map (algebraMap E R) * B.map (algebraMap E R) =
      diagonal fun i ↦ algebraMap E R (d i) := by
    rw [← conjTranspose_map _ algebraMap_star_comm, ← Matrix.map_mul, ← Matrix.map_mul, hBd,
      diagonal_map (map_zero _)]
  obtain ⟨A, hA⟩ := exists_conjTranspose_mul_mul_eq_diagonal_of_isSelfAdjoint hd_star hd
    (J := J) (X := X * B.map (algebraMap E R)) (by
      rw [← hBd', ← hX, conjTranspose_mul]
      simp only [Matrix.mul_assoc])
  -- `A* J A = diag(d) = B* J' B`, so `A B⁻¹` carries `J` to `J'`.
  have hA' : IsUnit A := isUnit_of_mul_isUnit_right (hA ▸ hdu)
  rw [← star_eq_conjTranspose] at hA hBd
  refine ⟨↑(hA'.unit * hB.unit⁻¹), ?_⟩
  rw [← star_eq_conjTranspose]
  exact Units.star_mul_inv_mul_eq_of_star_mul_mul_eq hA hBd

end NumberField.IsCMField
