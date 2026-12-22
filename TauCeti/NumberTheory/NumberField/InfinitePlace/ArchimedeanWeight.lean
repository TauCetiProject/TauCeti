/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.ProperFace
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
import TauCeti.Algebra.Order.BigOperators.ProperFace

/-!
# Archimedean weights of a number field

Let `F` be a number field of signature `(r₁, r₂)` and degree `d = r₁ + 2 r₂`. A weight of a
Hilbert or Bianchi modular form for `SL₂` over `F` is an *archimedean weight*: an even integer
`κ_v ≥ 2` at every infinite place `v`. Its size is measured by
`Δ(κ) = ∏_{v real} κ_v · ∏_{v complex} κ_v² = ∏_v κ_v ^ m_v`, where `m_v ∈ {1, 2}` is the
multiplicity of `v`.

The coefficient system of weight `κ` is the algebraic representation
`⨂_{v real} Sym^{κ_v - 2}(ℂ²) ⊗ ⨂_{v complex} (Sym^{κ_v/2 - 1}(ℂ²) ⊗ conj Sym^{κ_v/2 - 1}(ℂ²))`.
It has one tensor factor for each of the `d` complex embeddings `σ` of `F`, with exponent
`t_σ = κ_v - 2` when `σ` is the real embedding of a real place `v` and `t_σ = κ_v / 2 - 1` when
`σ` is one of the two embeddings of a complex place `v`. The tuple `t` is the *embedding tuple*
of `κ`, and the coefficient system has dimension `D(t + 1) = ∏_σ (t_σ + 1)`.

This file records how the embedding tuple compares with `κ`: `D(t + 1) ≤ Δ(κ)`, and every
coordinate `t_σ + 1` is at least `κ_v / 2` for the place `v` of `σ`, hence at least half the
smallest weight. Combined with the saving at a missing coordinate for proper-face sums, an error
term `B_c(t + 1)` of total degree below `d` is therefore at most a constant times
`Δ(κ) / min_v κ_v`, which is the shape of Fu's sharp bound for cusp forms of weight `κ`.

## Main definitions

* `TauCeti.ArchimedeanWeight F`: the archimedean weights of `F`.
* `TauCeti.ArchimedeanWeight.delta`: the size `Δ(κ) = ∏_v κ_v ^ m_v`.
* `TauCeti.ArchimedeanWeight.embeddingTuple`: the exponent `t_σ` at each complex embedding `σ`.

## Main results

* `TauCeti.ArchimedeanWeight.prod_embeddingTuple_add_one`:
  `∏_σ (t_σ + 1) = ∏_{v real} (κ_v - 1) · ∏_{v complex} (κ_v / 2)²`.
* `TauCeti.ArchimedeanWeight.prod_embeddingTuple_add_one_le_delta`: `∏_σ (t_σ + 1) ≤ Δ(κ)`.
* `TauCeti.ArchimedeanWeight.le_two_mul_embeddingTuple_add_one`: `κ_v ≤ 2 (t_σ + 1)` for the
  place `v` of `σ`.
* `TauCeti.ArchimedeanWeight.embeddingTuple_eq_zero_iff`: `t = 0` exactly at `κ = (2, …, 2)`.
* `TauCeti.ArchimedeanWeight.mul_properFaceSum_embeddingTuple_add_one_le`: if `a ≤ κ_v` for
  every `v`, then `a · B_c(t + 1) ≤ 2 (∑_s c_s) Δ(κ)`.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, §1 and §7.
* S. Marshall, *Bounds for the multiplicities of cohomological automorphic forms on `GL₂`*, Ann.
  of Math. (2) 175 (2012), 1629–1651, §2.1.
-/

public section

open Finset NumberField NumberField.InfinitePlace

namespace TauCeti

variable (F : Type*) [Field F]

/-- An archimedean weight of the number field `F`: an even integer `κ_v ≥ 2` at every infinite
place `v` of `F`. These are the weights of holomorphic Hilbert modular forms at the real places and
of cohomological forms at the complex places of `SL₂` over `F`. -/
structure ArchimedeanWeight where
  /-- The weight `κ_v` at the infinite place `v`. -/
  toFun : InfinitePlace F → ℕ
  /-- Every weight `κ_v` is even. -/
  even' : ∀ v, Even (toFun v)
  /-- Every weight `κ_v` is at least `2`. -/
  two_le' : ∀ v, 2 ≤ toFun v

namespace ArchimedeanWeight

variable {F}

instance : FunLike (ArchimedeanWeight F) (InfinitePlace F) ℕ where
  coe := toFun
  coe_injective κ κ' h := by cases κ; cases κ'; congr

variable (κ : ArchimedeanWeight F)

/-- A weight built from a function coerces back to that function. -/
@[simp]
theorem coe_mk (f : InfinitePlace F → ℕ) (h₁ : ∀ v, Even (f v)) (h₂ : ∀ v, 2 ≤ f v) :
    ⇑(⟨f, h₁, h₂⟩ : ArchimedeanWeight F) = f :=
  (rfl)

/-- The structure projection is the coercion to a function. -/
@[simp]
theorem toFun_eq_coe : κ.toFun = κ :=
  (rfl)

/-- Two archimedean weights agreeing at every place are equal. -/
@[ext]
theorem ext {κ κ' : ArchimedeanWeight F} (h : ∀ v, κ v = κ' v) : κ = κ' :=
  DFunLike.ext _ _ h

/-- Every weight `κ_v` is even. -/
theorem even (v : InfinitePlace F) : Even (κ v) :=
  κ.even' v

/-- Every weight `κ_v` is at least `2`. -/
theorem two_le (v : InfinitePlace F) : 2 ≤ κ v :=
  κ.two_le' v

/-- Twice half of a weight `κ_v` is `κ_v`, since `κ_v` is even. -/
theorem two_mul_div_two (v : InfinitePlace F) : 2 * (κ v / 2) = κ v :=
  Nat.two_mul_div_two_of_even (κ.even v)

variable (F) in
/-- The parallel archimedean weight `(n, …, n)`, for an even integer `n ≥ 2`. -/
def const (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) : ArchimedeanWeight F :=
  ⟨fun _ ↦ n, fun _ ↦ hn, fun _ ↦ h2⟩

/-- The parallel weight `(n, …, n)` is `n` at every place. -/
@[simp]
theorem const_apply (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (v : InfinitePlace F) :
    const F n hn h2 v = n :=
  (rfl)

/-! ### The embedding tuple -/

open scoped Classical in
/-- The embedding tuple of an archimedean weight `κ`: the exponent `t_σ` of the symmetric power at
the complex embedding `σ` in the coefficient system of weight `κ`. It is `κ_v - 2` when the place
`v` of `σ` is real and `κ_v / 2 - 1` when it is complex, so that the two conjugate embeddings of a
complex place carry the same exponent. -/
noncomputable def embeddingTuple (σ : F →+* ℂ) : ℕ :=
  if (InfinitePlace.mk σ).IsReal then κ (InfinitePlace.mk σ) - 2
  else κ (InfinitePlace.mk σ) / 2 - 1

/-- At a real embedding, `t_σ = κ_v - 2`. -/
theorem embeddingTuple_of_isReal {σ : F →+* ℂ} (h : (InfinitePlace.mk σ).IsReal) :
    κ.embeddingTuple σ = κ (InfinitePlace.mk σ) - 2 := by
  classical
  simp [embeddingTuple, h]

/-- At an embedding of a complex place, `t_σ = κ_v / 2 - 1`. -/
theorem embeddingTuple_of_isComplex {σ : F →+* ℂ} (h : (InfinitePlace.mk σ).IsComplex) :
    κ.embeddingTuple σ = κ (InfinitePlace.mk σ) / 2 - 1 := by
  classical
  simp [embeddingTuple, not_isReal_iff_isComplex.2 h]

/-- At a real embedding, `t_σ + 1 = κ_v - 1`. -/
theorem embeddingTuple_add_one_of_isReal {σ : F →+* ℂ} (h : (InfinitePlace.mk σ).IsReal) :
    κ.embeddingTuple σ + 1 = κ (InfinitePlace.mk σ) - 1 := by
  have := κ.two_le (InfinitePlace.mk σ)
  rw [κ.embeddingTuple_of_isReal h]
  omega

/-- At an embedding of a complex place, `t_σ + 1 = κ_v / 2`. -/
theorem embeddingTuple_add_one_of_isComplex {σ : F →+* ℂ} (h : (InfinitePlace.mk σ).IsComplex) :
    κ.embeddingTuple σ + 1 = κ (InfinitePlace.mk σ) / 2 := by
  have := κ.two_mul_div_two (InfinitePlace.mk σ)
  have := κ.two_le (InfinitePlace.mk σ)
  rw [κ.embeddingTuple_of_isComplex h]
  omega

/-- Conjugate embeddings carry the same exponent, since they define the same place. -/
@[simp]
theorem embeddingTuple_conjugate (σ : F →+* ℂ) :
    κ.embeddingTuple (ComplexEmbedding.conjugate σ) = κ.embeddingTuple σ := by
  have h := mk_conjugate_eq σ
  rcases isReal_or_isComplex (InfinitePlace.mk σ) with hσ | hσ
  · rw [κ.embeddingTuple_of_isReal hσ, κ.embeddingTuple_of_isReal (h ▸ hσ), h]
  · rw [κ.embeddingTuple_of_isComplex hσ, κ.embeddingTuple_of_isComplex (h ▸ hσ), h]

/-- Each coordinate `t_σ + 1` is at most the weight at the place of `σ`. -/
theorem embeddingTuple_add_one_le (σ : F →+* ℂ) :
    κ.embeddingTuple σ + 1 ≤ κ (InfinitePlace.mk σ) := by
  rcases isReal_or_isComplex (InfinitePlace.mk σ) with h | h
  · rw [κ.embeddingTuple_add_one_of_isReal h]
    exact Nat.sub_le _ _
  · rw [κ.embeddingTuple_add_one_of_isComplex h]
    exact Nat.div_le_self _ _

/-- Each coordinate `t_σ + 1` is at least half the weight at the place of `σ`. -/
theorem le_two_mul_embeddingTuple_add_one (σ : F →+* ℂ) :
    κ (InfinitePlace.mk σ) ≤ 2 * (κ.embeddingTuple σ + 1) := by
  have := κ.two_le (InfinitePlace.mk σ)
  rcases isReal_or_isComplex (InfinitePlace.mk σ) with h | h
  · rw [κ.embeddingTuple_add_one_of_isReal h]
    omega
  · rw [κ.embeddingTuple_add_one_of_isComplex h, κ.two_mul_div_two]

/-- The embedding tuple vanishes exactly at the weight `(2, …, 2)`, whose coefficient system is
trivial. -/
theorem embeddingTuple_eq_zero_iff : κ.embeddingTuple = 0 ↔ ∀ v, κ v = 2 := by
  refine ⟨fun h v ↦ ?_, fun h ↦ funext fun σ ↦ ?_⟩
  · have h₁ := κ.le_two_mul_embeddingTuple_add_one v.embedding
    rw [mk_embedding, congrFun h, Pi.zero_apply] at h₁
    have := κ.two_le v
    omega
  · rcases isReal_or_isComplex (InfinitePlace.mk σ) with hr | hc
    · simp [κ.embeddingTuple_of_isReal hr, h]
    · simp [κ.embeddingTuple_of_isComplex hc, h]

open scoped Classical in
/-- The parallel weight `(n, …, n)` has exponent `n - 2` at a real embedding and `n / 2 - 1` at an
embedding of a complex place. -/
@[simp]
theorem embeddingTuple_const (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (σ : F →+* ℂ) :
    (const F n hn h2).embeddingTuple σ =
      if (InfinitePlace.mk σ).IsReal then n - 2 else n / 2 - 1 := by
  simp [embeddingTuple]

/-- The weight `(2, …, 2)` has embedding tuple `0`. -/
@[simp]
theorem embeddingTuple_const_two : (const F 2 even_two le_rfl).embeddingTuple = 0 := by
  ext σ
  simp

/-! ### The size `Δ(κ)` -/

variable [NumberField F]

/-- The size `Δ(κ) = ∏_{v real} κ_v · ∏_{v complex} κ_v²` of an archimedean weight, written as
`∏_v κ_v ^ m_v` with `m_v` the multiplicity of the infinite place `v`. -/
noncomputable def delta : ℕ :=
  ∏ v, κ v ^ v.mult

/-- The size `Δ(κ)` is `∏_v κ_v ^ m_v`. -/
theorem delta_def : κ.delta = ∏ v, κ v ^ v.mult :=
  (rfl)

/-- The size of the parallel weight `(n, …, n)` is `n ^ [F : ℚ]`. -/
@[simp]
theorem delta_const (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) :
    (const F n hn h2).delta = n ^ Module.finrank ℚ F := by
  simp_rw [delta_def, const_apply]
  rw [prod_pow_eq_pow_sum, sum_mult_eq]

open scoped Classical in
/-- The dimension `D(t + 1) = ∏_σ (t_σ + 1)` of the coefficient system of weight `κ` is
`∏_{v real} (κ_v - 1) · ∏_{v complex} (κ_v / 2)²`. -/
theorem prod_embeddingTuple_add_one :
    ∏ σ, (κ.embeddingTuple σ + 1) =
      (∏ v with v.IsReal, (κ v - 1)) * ∏ v with v.IsComplex, (κ v / 2) ^ 2 := by
  let g (v : InfinitePlace F) : ℕ := if v.IsReal then κ v - 1 else κ v / 2
  have hg (σ : F →+* ℂ) : κ.embeddingTuple σ + 1 = g (InfinitePlace.mk σ) := by
    rcases isReal_or_isComplex (InfinitePlace.mk σ) with h | h
    · simp [g, h, κ.embeddingTuple_add_one_of_isReal h]
    · simp [g, not_isReal_iff_isComplex.2 h, κ.embeddingTuple_add_one_of_isComplex h]
  simp_rw [hg]
  rw [prod_comp_mk, ← prod_filter_mul_prod_filter_not univ IsReal]
  congr 1
  · refine prod_congr rfl fun v hv ↦ ?_
    have hv : v.IsReal := (mem_filter.1 hv).2
    simp [g, hv, hv.mult_eq_one]
  · refine prod_congr (by ext; simp [not_isReal_iff_isComplex]) fun v hv ↦ ?_
    have hv : v.IsComplex := (mem_filter.1 hv).2
    simp [g, not_isReal_iff_isComplex.2 hv, hv.mult_eq_two]

/-- The dimension `D(t + 1) = ∏_σ (t_σ + 1)` of the coefficient system of weight `κ` is at most
the size `Δ(κ)`. -/
theorem prod_embeddingTuple_add_one_le_delta : ∏ σ, (κ.embeddingTuple σ + 1) ≤ κ.delta :=
  calc ∏ σ, (κ.embeddingTuple σ + 1) ≤ ∏ σ : F →+* ℂ, κ (InfinitePlace.mk σ) :=
        prod_le_prod fun σ _ ↦ κ.embeddingTuple_add_one_le σ
    _ = κ.delta := by rw [prod_comp_mk, delta_def]

/-! ### Saving against the smallest weight -/

/-- **The saving at the smallest weight.** For nonnegative proper-face coefficients `c` indexed by
the complex embeddings of `F` and any `a` with `a ≤ κ_v` at every infinite place, the proper-face
sum at `x = t + 1` satisfies `a · B_c(t + 1) ≤ 2 (∑_{s ⊊ ι} c_s) Δ(κ)`. Taking `a = min_v κ_v`,
an error controlled by `c` is at most `2 (∑ c_s) Δ(κ) / min_v κ_v`. -/
theorem mul_properFaceSum_embeddingTuple_add_one_le [DecidableEq (F →+* ℂ)] {R : Type*}
    [CommSemiring R] [PartialOrder R] [IsOrderedRing R] {c : Finset (F →+* ℂ) → R}
    (hc : ∀ s ⊂ univ, 0 ≤ c s) {a : R} (ha : ∀ v, a ≤ κ v) :
    a * properFaceSum c (fun σ ↦ (κ.embeddingTuple σ + 1 : R)) ≤
      2 * (∑ s ∈ (univ : Finset (F →+* ℂ)).ssubsets, c s) * κ.delta := by
  set x : (F →+* ℂ) → R := fun σ ↦ (κ.embeddingTuple σ + 1 : R)
  have hx : ∀ σ, 1 ≤ x σ := fun σ ↦ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hB : 0 ≤ properFaceSum c x := properFaceSum_nonneg hc fun σ ↦ zero_le_one.trans (hx σ)
  have hsum : 0 ≤ ∑ s ∈ (univ : Finset (F →+* ℂ)).ssubsets, c s :=
    sum_nonneg fun s hs ↦ hc s (mem_ssubsets.1 hs)
  -- the smallest coordinate `m = t_{σ₀} + 1` controls `a ≤ 2 m` and saves a factor `m`
  obtain ⟨σ₀, -, hσ₀⟩ := exists_min_image univ (κ.embeddingTuple ·) univ_nonempty
  have hm : ∀ σ, (κ.embeddingTuple σ₀ + 1 : R) ≤ x σ := fun σ ↦
    add_le_add_left (Nat.mono_cast (hσ₀ σ (mem_univ σ))) 1
  have ha₀ : a ≤ 2 * (κ.embeddingTuple σ₀ + 1 : R) := by
    refine (ha (InfinitePlace.mk σ₀)).trans ?_
    exact_mod_cast Nat.mono_cast (α := R) (κ.le_two_mul_embeddingTuple_add_one σ₀)
  have hD : ∏ σ, x σ ≤ (κ.delta : R) := by
    have := Nat.mono_cast (α := R) κ.prod_embeddingTuple_add_one_le_delta
    simpa [x] using this
  calc a * properFaceSum c x ≤ 2 * ((κ.embeddingTuple σ₀ + 1 : R) * properFaceSum c x) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ha₀ hB
    _ ≤ 2 * ((∑ s ∈ (univ : Finset (F →+* ℂ)).ssubsets, c s) * ∏ σ, x σ) :=
        mul_le_mul_of_nonneg_left (mul_properFaceSum_le hc hx hm) zero_le_two
    _ ≤ 2 * (∑ s ∈ (univ : Finset (F →+* ℂ)).ssubsets, c s) * κ.delta := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hsum) zero_le_two

end ArchimedeanWeight

end TauCeti
