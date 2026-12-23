/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ParameterFamily
import TauCeti.NumberTheory.NumberField.InfinitePlace.Trace
import TauCeti.NumberTheory.Transcendental.SchneiderLang.Corollaries

/-!
# Baker's theorem on the linear independence of logarithms

Let `𝓛 = TauCeti.algebraicLogs` be the `ℚ`-vector space of logarithms of algebraic numbers.
Baker's theorem says that if `λ₁, …, λₙ ∈ 𝓛` are linearly independent over `ℚ`, then
`1, λ₁, …, λₙ` are linearly independent over the field of algebraic numbers. Equivalently, a
linear combination `β₁λ₁ + ⋯ + βₙλₙ` with algebraic coefficients, not all zero, is
transcendental.

We follow the route of Bertrand and Masser through the Schneider–Lang criterion in several
variables, as presented by Waldschmidt (§4.2). Its core is the following statement (Waldschmidt,
Theorem 4.5): if `K` is a number field with an embedding `σ : K →+* ℂ`, `(b₁, …, b_d)` is a
`ℚ`-basis of `K` and `ℓ₁, …, ℓ_d ∈ 𝓛` are such that `σ(b₁)ℓ₁ + ⋯ + σ(b_d)ℓ_d` is algebraic, then
`ℓ₁ = ⋯ = ℓ_d = 0`.

The trace form of `K` turns this into an application of the homogeneous corollaries of the
Schneider–Lang criterion. The `ℚ`-linear map `φ(η) = ∑ᵢ Tr(η bᵢ) ℓᵢ` takes values in `𝓛`, and
`φ(η) = ∑_τ τ(η) y_τ` with `y_τ = ∑ᵢ τ(bᵢ) ℓᵢ`, the sum running over the embeddings
`τ : K →+* ℂ`. Let `S` be the set of embeddings with `y_τ ≠ 0`. The points
`x_i = (τ(bᵢ))_{τ ∈ S}` of `ℂ^S` have algebraic coordinates and are linearly independent over
`ℚ`, and the points `w_μ = (τ(μ) y_τ)_{τ ∈ S}`, `μ ∈ K`, span `ℂ^S` by Dedekind's independence of
characters. Since `x_i · w_μ = φ(bᵢ μ) ∈ 𝓛`, every `exp (x_i · w_μ)` is algebraic. Now
`y_σ = ∑ᵢ σ(bᵢ) ℓᵢ` is algebraic by assumption. If it vanishes, then `#S < d` and the
corollary for `d₀ = 0` gives a contradiction unless `S` is empty; if it does not, the first
coordinates `σ(μ) y_σ` of the `w_μ` are algebraic and the corollary for `d₀ = 1` gives a
contradiction. Hence `y = 0`, and since the conjugate vectors `(τ(bᵢ))_τ` of the basis are linearly
independent over `ℂ`, also `ℓ = 0`.

## Main results

* `TauCeti.Baker.eq_zero_of_isAlgebraic_sum_mul`: Waldschmidt's Theorem 4.5.
* `TauCeti.Baker.transcendental_sum_mul_of_linearIndependent`: for `ℚ`-linearly independent
  `λ₁, …, λₙ ∈ 𝓛` and algebraic `β₁, …, βₙ`, not all zero, `β₁λ₁ + ⋯ + βₙλₙ` is transcendental.
* `TauCeti.Baker.linearIndependent_cons_one_of_linearIndependent_rat`: **Baker's theorem**, the
  linear independence of `1, λ₁, …, λₙ` over the algebraic numbers `integralClosure ℚ ℂ`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Theorem 1.6, p. 3, and §4.2,
  Theorem 4.5, pp. 119–122.
* D. Bertrand and D. Masser, *Linear forms in elliptic integrals*, Invent. Math. 58 (1980),
  283–288.
* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.3, Theorem 4.19.
-/

public section

open Module

namespace TauCeti.Baker

/-- The vectors `(τ_v(bᵢ))_v` of images of a `ℚ`-basis under `m ≠ 0` ring homomorphisms
`τ_v : K →+* ℂ` are linearly independent over `ℚ`. -/
private theorem linearIndependent_embeddings_basis {K ι : Type*} [Field K] [CharZero K] {m : ℕ}
    [NeZero m]
    (τ : Fin m → K →+* ℂ) (b : Basis ι ℚ K) :
    LinearIndependent ℚ fun i v ↦ τ v (b i) := by
  let f : K →ₗ[ℚ] Fin m → ℂ := LinearMap.pi fun v ↦ (τ v).toRatAlgHom.toLinearMap
  have hf : Function.Injective f := fun a a' h ↦ (τ 0).injective (congrFun h 0)
  exact b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hf)

section NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]

/-- The linear form `η ↦ ∑ᵢ Tr(η bᵢ) ℓᵢ`, written through the embeddings of `K`. -/
private theorem sum_trace_mul_mul_eq (b : ι → K) (l : ι → ℂ) (η : K) :
    ∑ i, (Algebra.trace ℚ K (η * b i) : ℂ) * l i =
      ∑ τ : K →+* ℂ, τ η * ∑ i, τ (b i) * l i := by
  simp_rw [← eq_ratCast (algebraMap ℚ ℂ), NumberField.algebraMap_trace_eq_sum_embeddings,
    Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
  exact Finset.sum_comm

/-- A rational combination of elements of `𝓛`, with coefficients cast to `ℂ`, lies in `𝓛`. -/
private theorem sum_ratCast_mul_mem_algebraicLogs (q : ι → ℚ) {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) : ∑ i, (q i : ℂ) * l i ∈ algebraicLogs :=
  Submodule.sum_mem _ fun i _ ↦ by
    rw [← Rat.smul_def]
    exact Submodule.smul_mem _ _ (hl i)

omit [NumberField K] in
/-- For an enumeration `e` of the embeddings `τ` with `y τ ≠ 0`, the vectors `(τ_v(μ) y(τ_v))_v`
for `μ ∈ K` span `ℂ^m`, by Dedekind's independence of characters. -/
private theorem span_range_equiv_mul_eq_top {y : (K →+* ℂ) → ℂ} {m : ℕ}
    (e : Fin m ≃ {τ // y τ ≠ 0}) :
    Submodule.span ℂ (Set.range fun (μ : K) v ↦ (e v : K →+* ℂ) μ * y (e v)) = ⊤ := by
  have := span_range_mul_monoidHom_apply_eq_top (f := fun v ↦ (e v : K →+* ℂ).toMonoidHom)
    (fun v w h ↦ e.injective (Subtype.val_injective (RingHom.toMonoidHom_injective h)))
    fun v ↦ (e v).property
  simpa [mul_comm] using this

/-- If `∑ᵢ τ(bᵢ) ℓᵢ = 0` for every embedding `τ` of `K`, then `ℓ = 0`: the conjugate vectors of a
basis are linearly independent over `ℂ`. -/
private theorem eq_zero_of_forall_sum_embeddings_mul_eq_zero (b : Basis ι ℚ K) {l : ι → ℂ}
    (h : ∀ τ : K →+* ℂ, ∑ i, τ (b i) * l i = 0) : l = 0 := by
  ext j
  refine Fintype.linearIndependent_iff.1
    (NumberField.linearIndependent_canonicalEmbedding_comp_iff.2 b.linearIndependent) l
    (funext fun τ ↦ ?_) j
  simpa [NumberField.canonicalEmbedding.apply_at, mul_comm] using h τ

omit [NumberField K] in
/-- Summing `f a * y a` over an enumeration of the `a` with `y a ≠ 0` is summing over all `a`. -/
private theorem sum_equiv_mul_eq_sum {α : Type*} [Fintype α] {y : α → ℂ} (f : α → ℂ) {m : ℕ}
    (e : Fin m ≃ {a // y a ≠ 0}) : ∑ v, f (e v) * y (e v) = ∑ a, f a * y a := by
  classical
  rw [e.sum_comp (fun t ↦ f t * y t),
    ← Finset.sum_filter_of_ne (p := fun a ↦ y a ≠ 0) fun a _ ha ↦ right_ne_zero_of_mul ha]
  exact (Finset.sum_subtype _ (fun a ↦ by simp) (fun a ↦ f a * y a)).symm

end NumberField

/-- **Waldschmidt's Theorem 4.5.** Let `K` be a number field, given as a field of characteristic
zero with a finite basis `b` over `ℚ`, let `σ : K →+* ℂ` be an embedding, and let `ℓᵢ ∈ 𝓛` be
logarithms of algebraic numbers. If `∑ᵢ σ(bᵢ) ℓᵢ` is algebraic, then every `ℓᵢ` vanishes. -/
theorem eq_zero_of_isAlgebraic_sum_mul {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    (σ : K →+* ℂ) (b : Basis ι ℚ K) {l : ι → ℂ} (hl : ∀ i, l i ∈ algebraicLogs)
    (h : IsAlgebraic ℚ (∑ i, σ (b i) * l i)) : l = 0 := by
  classical
  have : FiniteDimensional ℚ K := b.finiteDimensional_of_finite
  have : NumberField K := ⟨⟩
  -- `y τ = ∑ᵢ τ(bᵢ) ℓᵢ`, so that `∑ᵢ Tr(η bᵢ) ℓᵢ = ∑_τ τ(η) y_τ`.
  set y : (K →+* ℂ) → ℂ := fun τ ↦ ∑ i, τ (b i) * l i with hy
  have hφ (η : K) : ∑ τ, τ η * y τ ∈ algebraicLogs := by
    rw [hy, ← sum_trace_mul_mul_eq]
    exact sum_ratCast_mul_mem_algebraicLogs _ hl
  -- It suffices to show `y = 0`, since the conjugate vectors of `b` are independent over `ℂ`.
  refine eq_zero_of_forall_sum_embeddings_mul_eq_zero b fun τ ↦ ?_
  by_contra hτ₀
  -- The embeddings with `y τ ≠ 0` index the coordinates of `ℂ^S`.
  let S := {τ : K →+* ℂ // y τ ≠ 0}
  have hcard : Fintype.card (K →+* ℂ) = Fintype.card ι := by
    rw [NumberField.Embeddings.card K ℂ, finrank_eq_card_basis b]
  have hS : Fintype.card S ≤ Fintype.card ι := hcard ▸ Fintype.card_subtype_le _
  have halg (τ : K →+* ℂ) (a : K) : IsAlgebraic ℚ (τ a) :=
    (Algebra.IsAlgebraic.isAlgebraic a).algHom τ.toRatAlgHom
  -- `x_i · w_μ = ∑_τ τ(bᵢ μ) y_τ` lies in `𝓛`, so its exponential is algebraic.
  have hexp {m : ℕ} (e : Fin m ≃ S) (i : ι) (μ : K) : IsAlgebraic ℚ
      (Complex.exp (∑ v, (e v : K →+* ℂ) (b i) * ((e v : K →+* ℂ) μ * y (e v)))) := by
    simp_rw [← mul_assoc, ← map_mul, sum_equiv_mul_eq_sum (fun τ : K →+* ℂ ↦ τ (b i * μ)) e,
      ← mem_algebraicLogs]
    exact hφ _
  have : NeZero (Fintype.card S) := ⟨(Fintype.card_pos_iff.2 ⟨⟨τ, hτ₀⟩⟩).ne'⟩
  by_cases hσ : y σ = 0
  · -- `σ ∉ S`, so `#S < [K : ℚ]`: the corollary for `d₀ = 0` applies.
    have hlt : Fintype.card S < Fintype.card ι :=
      hcard ▸ Fintype.card_subtype_lt (x := σ) (by simpa using hσ)
    let e := (Fintype.equivFin S).symm
    obtain ⟨i, μ, ht⟩ := SchneiderLang.exists_transcendental_exp_of_span_eq_top hlt _
      (fun i v ↦ halg _ _) (linearIndependent_embeddings_basis _ b) _
      (span_range_equiv_mul_eq_top e)
    exact ht (hexp e i μ)
  · -- `σ ∈ S`: enumerate `S` starting from `σ`, whose coordinates `σ(μ) y_σ` are algebraic, and
    -- apply the corollary for `d₀ = 1`.
    let e₁ := (Fintype.equivFin S).symm
    let e := (Equiv.swap 0 (e₁.symm ⟨σ, hσ⟩)).trans e₁
    have he : (e 0 : K →+* ℂ) = σ := by simp [e]
    obtain ⟨i, μ, ht⟩ := SchneiderLang.exists_transcendental_exp_of_isAlgebraic_coord hS _
      (fun i v ↦ halg _ _) (linearIndependent_embeddings_basis _ b) _
      (span_range_equiv_mul_eq_top e)
      (fun μ ↦ by rw [he]; exact (halg σ μ).mul h)
    exact ht (hexp e i μ)

/-- **Baker's theorem**, transcendence form. If `λ₁, …, λₙ ∈ 𝓛` are linearly independent over
`ℚ` and `β₁, …, βₙ` are algebraic, not all zero, then `β₁λ₁ + ⋯ + βₙλₙ` is transcendental. -/
theorem transcendental_sum_mul_of_linearIndependent {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hind : LinearIndependent ℚ l) {β : ι → ℂ}
    (hβ : ∀ i, IsAlgebraic ℚ (β i)) (hβ0 : β ≠ 0) : Transcendental ℚ (∑ i, β i * l i) := by
  intro halg
  apply hβ0
  -- Work in the number field `F` generated by the coefficients, with a basis `b`, and write
  -- `βᵢ = ∑ₖ cᵢₖ bₖ` with rational `cᵢₖ`.
  let F := IntermediateField.adjoin ℚ (Set.range β)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    fun _ ⟨i, hi⟩ ↦ hi ▸ (hβ i).isIntegral
  have : NumberField F := ⟨⟩
  let a (i : ι) : F := ⟨β i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let b := Module.finBasis ℚ F
  have hab (i : ι) : β i = ∑ k, (b.repr (a i) k : ℂ) * (b k : ℂ) := by
    rw [show β i = ((a i : F) : ℂ) from rfl]
    conv_lhs => rw [← b.sum_repr (a i)]
    simp [Rat.smul_def]
  -- Then `∑ᵢ βᵢ λᵢ = ∑ₖ bₖ ℓₖ` with `ℓₖ = ∑ᵢ cᵢₖ λᵢ ∈ 𝓛`, so every `ℓₖ` vanishes.
  have hsum : ∑ k, algebraMap F ℂ (b k) * ∑ i, (b.repr (a i) k : ℂ) * l i =
      ∑ i, β i * l i := by
    simp_rw [hab, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [IntermediateField.algebraMap_apply]
    ring
  have hℓ := eq_zero_of_isAlgebraic_sum_mul (algebraMap F ℂ) b
    (fun k ↦ sum_ratCast_mul_mem_algebraicLogs _ hl) (hsum ▸ halg)
  -- By the independence of the `λᵢ`, every `cᵢₖ` vanishes.
  have hc (i : ι) (k) : b.repr (a i) k = 0 := by
    refine Fintype.linearIndependent_iff.1 hind (fun i ↦ b.repr (a i) k) ?_ i
    simpa [Rat.smul_def] using congrFun hℓ k
  ext i
  simp [hab, hc]

/-- **Baker's theorem** (Waldschmidt, Theorem 1.6). If `λ₁, …, λₙ ∈ 𝓛` are linearly independent
over `ℚ`, then `1, λ₁, …, λₙ` are linearly independent over the algebraic numbers
`integralClosure ℚ ℂ`. -/
theorem linearIndependent_cons_one_of_linearIndependent_rat {n : ℕ} (l : Fin n → ℂ)
    (hl : ∀ i, l i ∈ algebraicLogs) (hind : LinearIndependent ℚ l) :
    LinearIndependent (integralClosure ℚ ℂ) (Fin.cons (1 : ℂ) l : Fin (n + 1) → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Subalgebra.smul_def,
    smul_eq_mul, mul_one] at hg
  have hsucc : (fun i : Fin n ↦ (g i.succ : ℂ)) = 0 := by
    by_contra hne
    refine transcendental_sum_mul_of_linearIndependent hl hind
      (fun i ↦ (g i.succ).property.isAlgebraic) hne ?_
    rw [eq_neg_of_add_eq_zero_right hg]
    exact (g 0).property.isAlgebraic.neg
  have h0 : (g 0 : ℂ) = 0 := by
    rw [← hg, left_eq_add]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [congrFun hsucc i, Pi.zero_apply, zero_mul]
  exact Fin.cases (Subtype.ext h0) fun i ↦ Subtype.ext (congrFun hsucc i)

end TauCeti.Baker
