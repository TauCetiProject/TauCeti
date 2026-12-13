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
import TauCeti.RingTheory.Valuation.Pair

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

Landherr's theorem in matrix form follows: if `X* J X = diag(s)` for a sign vector `s` and a square
matrix `X` over `𝔸_∞ × 𝔸_f`, then `A* J A = diag(s)` for a square matrix `A` over `E`. One column
at a time, the Hasse principle gives a rational `w` with `w* J w = s_j`, and an adelic shear of
`X`, whose coefficients `a` and `b = 1 + σ a` have the same norm `conj a * a = conj b * b`, frames
the orthogonal complement of `w`.

## Main results

* `NumberField.IsCMField.exists_star_dotProduct_mulVec_eq_one`: the Hasse principle for
  representing `1`.
* `NumberField.IsCMField.exists_conjTranspose_mul_mul_eq_diagonal`: a matrix that is adelically
  equivalent to `diag(s)` is rationally equivalent to it.

## Provenance

Adapted from `New.Core.exists_form_eq_one`, `New.Core.exists_norm_eq_norm_one_add_mul`,
`New.Core.conjTranspose_one_add_mul_mul_self`, `New.Core.exists_gram_eq_gram_compl_add_single` and
`New.Core.exists_rat_frame_of_adelic` in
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

/-- In a commutative ring `A` with involution in which `2` is a unit and which has a valuation
pair `S`, for every `x` there are `a` and `b = 1 + x a` with `conj a * a = conj b * b`. -/
private theorem exists_one_add_mul_eq_and_star_mul_self_eq {A : Type*} [CommRing A] [StarRing A]
    {S : Subring A} (hS : S.IsValuationPair) (h2 : IsUnit (2 : A)) (x : A) :
    ∃ a b : A, 1 + x * a = b ∧ star a * a = star b * b := by
  -- An idempotent `e` with `d = x (1 - x) - e (x (1 - x) - (1 + x))` dividing both terms.
  obtain ⟨e, he, hle⟩ := Subring.isValuationPair_iff.1 hS (x * (1 - x)) (1 + x)
  obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.1
    (le_sup_left.trans hle (Submodule.mem_span_singleton_self _))
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1
    (le_sup_right.trans hle (Submodule.mem_span_singleton_self _))
  rw [Subring.smul_def, smul_eq_mul] at hp hq
  have he' : (e : A) * e = e := congrArg Subtype.val he
  -- As `(2 - x) (1 + x) - x (1 - x) = 2` is a unit, so is `d`, with inverse `z`.
  obtain ⟨t, ht⟩ := h2.exists_left_inv
  set z : A := t * ((2 - x) * q - p)
  have hz : z * (x * (1 - x) - e * (x * (1 - x) - (1 + x))) = 1 := by
    linear_combination ht + t * (2 - x) * hq - t * hp
  refine ⟨z * (x * (1 - e) - star (e : A)), z * (x * (1 - star (e : A)) + e), ?_, ?_⟩
  · linear_combination (-1 : A) * hz
  · -- Both brackets have norm `x x* (1 - e) (1 - e*) + e e*`, as `e` and `e*` are idempotent.
    have he_star : star (e : A) * star (e : A) = star (e : A) := by rw [← star_mul, he']
    simp only [star_mul', star_sub, star_add, star_one, star_star]
    linear_combination star z * z * (x + star x) * (he_star + he')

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

/-- Let `J` be hermitian, `c* = c`, `c c = 1`, `w* (c J) w = 1`, and `J'` the projection of `J`
to the orthogonal complement of `w`. For every `A` there is `A'`, namely `A` with its columns
projected to that complement and `w` added to column `j`, with `A'* J A' = A* J' A + c eⱼ eⱼᵀ`. -/
private theorem exists_gram_eq_gram_compl_add_single {J : Matrix n n E} (hJ : Jᴴ = J) {c : E}
    (hc_star : star c = c) (hc : c * c = 1) {w : Matrix n Unit E} (hw : wᴴ * (c • J) * w = 1)
    (A : Matrix n n E) (j : n) :
    ∃ A' : Matrix n n E,
      A'ᴴ * J * A' = Aᴴ * (J - c • J * w * wᴴ * J) * A + single j j c := by
  let J' : Matrix n n E := J - c • J * w * wᴴ * J
  let β : Matrix Unit n E := -c • wᴴ * J * A + single () j 1
  have hw_norm : wᴴ * J * w = c • 1 := by simp [← hw, smul_smul, hc]
  have hJ'_w : J' * w = 0 := by
    simp [J', Matrix.sub_mul, Matrix.mul_assoc, hw_norm, smul_smul, hc]
  have hw_J' : wᴴ * J' = 0 := by
    simp [J', Matrix.mul_sub, ← Matrix.mul_assoc, hw_norm, smul_smul, hc]
  have h_pair : wᴴ * J * (A + w * β) = c • single () j 1 := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, hw_norm, β, smul_smul, hc]
  refine ⟨A + w * β, ?_⟩
  calc _ = (A + w * β)ᴴ * J' * (A + w * β) +
          c • ((wᴴ * J * (A + w * β))ᴴ * (wᴴ * J * (A + w * β))) := by
        simp [J', hJ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = Aᴴ * J' * A + single j j c := by
        simp [h_pair, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hJ'_w, hw_J', hc, hc_star,
          ← Matrix.mul_assoc J' w]

variable {R : Type*} [CommRing R] [StarRing R] [Algebra E R] [StarModule E R]

/-- **Partial rational frames from adelic ones**, over a ring `R` into which `E` maps, assuming
that a hermitian matrix representing `1` over `R` represents `1` over `E`, and that every `σ : R`
admits `a` and `b = 1 + σ a` of the same norm. If `X* J X = Σ_{i ∈ t} s_i eᵢ eᵢᵀ` over `R`, then
`A* J A = Σ_{i ∈ t} s_i eᵢ eᵢᵀ` for a matrix `A` over `E`. -/
private theorem exists_conjTranspose_mul_mul_eq_sum_single
    (hrep : ∀ K : Matrix n n E, Kᴴ = K → ∀ z : Matrix n Unit R,
      zᴴ * K.map (algebraMap E R) * z = 1 → ∃ w : Matrix n Unit E, wᴴ * K * w = 1)
    (hnorm : ∀ σ : R, ∃ a b : R, 1 + σ * a = b ∧ star a * a = star b * b) (s : n → ℤˣ)
    (t : Finset n) {J : Matrix n n E} {X : Matrix n n R} (hJ : Jᴴ = J)
    (hX : Xᴴ * J.map (algebraMap E R) * X = ∑ i ∈ t, single i i ((s i : ℤ) : R)) :
    ∃ A : Matrix n n E, Aᴴ * J * A = ∑ i ∈ t, single i i ((s i : ℤ) : E) := by
  induction t using Finset.induction generalizing J X with
  | empty => exact ⟨0, by simp⟩
  | insert j t hj ih =>
    -- `X u`, column `j` of `X` times `c = s_j`, has norm `1` for `c J`; so has a rational `w`.
    let c : E := (s j : ℤ)
    let u : Matrix n Unit R := single j () (algebraMap E R c)
    set D : Matrix n n R := ∑ i ∈ insert j t, single i i ((s i : ℤ) : R)
    have h_column : D * u = algebraMap E R c • u := by
      simp +contextual [D, Matrix.sum_mul, Finset.sum_eq_single j, u, c]
    have hu : uᴴ * u = 1 := by simp [u, c, ← ext_iff, ← Int.cast_mul]
    obtain ⟨w, hw⟩ := hrep (c • J) (by simp [c, hJ]) (X * u) <| calc
      _ = algebraMap E R c • (uᴴ * (Xᴴ * J.map (algebraMap E R) * X * u)) := by
          simp [map_smul' _ _ _ (map_mul (algebraMap E R)), Matrix.mul_assoc]
      _ = 1 := by simp [hX, h_column, hu, smul_smul, c, ← Int.cast_mul]
    -- Shear `X` to `X'`: column `j` becomes `0`, and `a r_i` times `X u` is added to column `i`,
    -- for `r_i` the product of `w` with that column and `a` of the same norm as `1 + σ a`.
    let v : Matrix Unit n R := (wᴴ * J).map (algebraMap E R)
    let r : Matrix Unit n R := v * X * (1 + -u * uᴴ)
    obtain ⟨a₀, b₀, hb₀, hn₀⟩ := hnorm ((v * X * u) () ())
    let a : Matrix Unit Unit R := of fun _ _ ↦ a₀
    let b : Matrix Unit Unit R := of fun _ _ ↦ b₀
    have hb : 1 + v * X * u * a = b := by ext ⟨⟩ ⟨⟩; simpa [a, b, Matrix.mul_apply] using hb₀
    have h_norm : aᴴ * a = bᴴ * b := by ext ⟨⟩ ⟨⟩; simpa [a, b, Matrix.mul_apply] using hn₀
    let ρ : Matrix Unit n R := a * r + -uᴴ
    let X' : Matrix n n R := X + X * u * ρ
    have h_pair : v * X' = b * r := by
      simp [← hb, X', ρ, r, Matrix.mul_add, Matrix.mul_assoc, Matrix.add_mul]
      abel
    have h_row : uᴴ * D = algebraMap E R c • uᴴ := by
      simpa [D, conjTranspose_sum, c] using congrArg Matrix.conjTranspose h_column
    have hD : D = (∑ i ∈ t, single i i ((s i : ℤ) : R)) + algebraMap E R c • (u * uᴴ) := by
      simp [D, u, c, hj, add_comm, ← Int.cast_mul]
    have h_shear : X'ᴴ * J.map (algebraMap E R) * X' =
        (∑ i ∈ t, single i i ((s i : ℤ) : R)) + algebraMap E R c • (rᴴ * (aᴴ * a) * r) :=
      calc _ = (1 + u * ρ)ᴴ * D * (1 + u * ρ) := by
            simp [D, ← hX, X', Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = D + algebraMap E R c • (u * ρ + (u * ρ)ᴴ + ρᴴ * ρ) :=
            conjTranspose_one_add_mul_mul_self hu h_column h_row ρ
        _ = _ := by
            simp [hD, ρ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
            abel
    -- Projecting `J` to the complement of `w` subtracts `c r* b* b r = c r* a* a r`.
    let J' : Matrix n n E := J - c • J * w * wᴴ * J
    have h_frame : X'ᴴ * J'.map (algebraMap E R) * X' = ∑ i ∈ t, single i i ((s i : ℤ) : R) :=
      calc _ = X'ᴴ * J.map (algebraMap E R) * X' - algebraMap E R c • ((v * X')ᴴ * (v * X')) := by
            simp [J', v, hJ, ← conjTranspose_map (algebraMap E R) algebraMap_star_comm,
              Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
              map_smul' _ _ _ (map_mul (algebraMap E R))]
        _ = _ := by simp [h_shear, h_pair, h_norm, Matrix.mul_assoc]
    obtain ⟨A, hA⟩ := ih (by simp [J', c, hJ, Matrix.mul_assoc]) h_frame
    rw [Finset.sum_insert hj, add_comm, ← hA]
    exact exists_gram_eq_gram_compl_add_single hJ (by simp [c]) (by simp [c, ← Int.cast_mul]) hw A j

end Core

namespace NumberField.IsCMField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation3 "E⁺" => maximalRealSubfield E

/-- **The Hasse principle for representing `1`.** Let `E` be a CM field containing a primitive
fourth and a primitive seventh root of unity, and `K` a hermitian matrix over `E`, not necessarily
invertible. If `z* K z = 1` for a vector `z` over the adeles `𝔸_∞ × 𝔸_f` of `E`, then `u* K u = 1`
for a vector `u` over `E`. -/
theorem exists_star_dotProduct_mulVec_eq_one {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) {n : Type*} [Fintype n] {K : Matrix n n E} (hK : K.IsHermitian)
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
  obtain ⟨a₁, b₁, h₁, n₁⟩ := exists_one_add_mul_eq_and_star_mul_self_eq (A := InfiniteAdeleRing E)
    (Subring.IsValuationPair.pi fun _ ↦ Subring.isValuationPair_top) (h2.map (RingHom.fst _ _)) σ.1
  obtain ⟨a₂, b₂, h₂, n₂⟩ := exists_one_add_mul_eq_and_star_mul_self_eq
    (FiniteAdeleRing.isValuationPair_integralAdeles (𝓞 E) E) (h2.map (RingHom.snd _ _)) σ.2
  exact ⟨(a₁, a₂), (b₁, b₂), Prod.ext h₁ h₂, Prod.ext n₁ n₂⟩

/-- **A matrix adelically equivalent to `diag(s)` is rationally equivalent to it.** Let `E` be a
CM field containing a primitive fourth and a primitive seventh root of unity, `J` a square matrix
over `E` and `s` a sign vector. If `X* J X = diag(s)` for a square matrix `X` over the adeles
`𝔸_∞ × 𝔸_f` of `E`, then `A* J A = diag(s)` for a square matrix `A` over `E`. -/
theorem exists_conjTranspose_mul_mul_eq_diagonal {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
    (h₇ : IsPrimitiveRoot ζ₇ 7) (s : n → ℤˣ) {J : Matrix n n E}
    {X : Matrix n n (InfiniteAdeleRing E × 𝔸ᶠ[E])}
    (hX : Xᴴ * J.map (algebraMap E _) * X =
      diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E × 𝔸ᶠ[E])) :
    ∃ A : Matrix n n E, Aᴴ * J * A = diagonal fun i ↦ ((s i : ℤ) : E) := by
  -- `J` is hermitian: `X` is invertible, and `diag(s)` is hermitian.
  have hu : IsUnit (Xᴴ * J.map (algebraMap E _) * X) :=
    hX ▸ isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ (s i).isUnit.map (Int.castRingHom _))
  have hJ : Jᴴ = J := map_injective (algebraMap E _).injective <|
    (isUnit_of_mul_isUnit_right hu).mul_right_cancel <|
      (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)).mul_left_cancel <| by
        dsimp only
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, conjTranspose_map _ algebraMap_star_comm]
        simpa [Matrix.mul_assoc, Pi.star_def] using congrArg conjTranspose hX
  have hrep (K : Matrix n n E) (hK : Kᴴ = K) (z : Matrix n Unit (InfiniteAdeleRing E × 𝔸ᶠ[E]))
      (hz : zᴴ * K.map (algebraMap E (InfiniteAdeleRing E × 𝔸ᶠ[E])) * z = 1) :
      ∃ w : Matrix n Unit E, wᴴ * K * w = 1 := by
    have hz' : replicateCol Unit (fun i ↦ z i ()) = z := Matrix.ext fun _ _ ↦ rfl
    rw [← hz', conjTranspose_replicateCol_mul_mul_replicateCol] at hz
    obtain ⟨u, hu⟩ := exists_star_dotProduct_mulVec_eq_one h₄ h₇ hK
      (by simpa using congrFun₂ hz () ())
    exact ⟨replicateCol Unit u, by
      rw [conjTranspose_replicateCol_mul_mul_replicateCol, hu, one_smul]⟩
  simpa [← sum_single_eq_diagonal] using exists_conjTranspose_mul_mul_eq_sum_single hrep
    exists_one_add_mul_eq_and_star_mul_self_eq_adele s Finset.univ hJ
    (by simpa [← sum_single_eq_diagonal] using hX)


end NumberField.IsCMField
