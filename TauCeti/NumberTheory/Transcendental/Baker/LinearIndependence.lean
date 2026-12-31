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
import TauCeti.Algebra.BigOperators.Finset.Filter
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
`τ : K →+* ℂ`. Suppose that `y ≠ 0`, and let `S` be the nonempty set of embeddings with
`y_τ ≠ 0`. The points `x_i = (τ(bᵢ))_{τ ∈ S}` of `ℂ^S` have algebraic coordinates and are linearly
independent over `ℚ`, and the points `w_μ = (y_τ τ(μ))_{τ ∈ S}`, `μ ∈ K`, span `ℂ^S` by Dedekind's
independence of characters. Since `x_i · w_μ = φ(bᵢ μ) ∈ 𝓛`, every `exp (x_i · w_μ)` is
algebraic. Now `y_σ = ∑ᵢ σ(bᵢ) ℓᵢ` is algebraic by assumption. If it vanishes, then `#S < d` and
the corollary for `d₀ = 0` gives a contradiction; if it does not, the first coordinates
`y_σ σ(μ)` of the `w_μ` are algebraic and the corollary for `d₀ = 1` gives a contradiction.
Hence `y = 0`, and since the conjugate vectors `(τ(bᵢ))_τ` of the basis are linearly independent
over `ℂ`, also `ℓ = 0`.

## Main results

* `TauCeti.Baker.eq_zero_of_isAlgebraic_sum_mul`: Waldschmidt's Theorem 4.5.
* `TauCeti.Baker.transcendental_sum_mul_of_linearIndependent`: for `ℚ`-linearly independent
  `λ₁, …, λₙ ∈ 𝓛` and algebraic `β₁, …, βₙ`, not all zero, `β₁λ₁ + ⋯ + βₙλₙ` is transcendental.
* `TauCeti.Baker.eq_zero_of_add_sum_mul_eq_zero`: **Baker's theorem**: for `ℚ`-linearly independent
  `λ₁, …, λₙ ∈ 𝓛`, a relation `β₀ + β₁λ₁ + ⋯ + βₙλₙ = 0` with algebraic coefficients is trivial;
  `TauCeti.Baker.eq_zero_of_add_sum_mul_eq_zero_of_linearIndepOn` is the same for a family indexed
  by a finite set.
* `TauCeti.Baker.linearIndependent_cons_one_of_linearIndependent_rat`: Baker's theorem as the
  linear independence of `1, λ₁, …, λₙ` over the algebraic numbers `integralClosure ℚ ℂ`.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren der
  mathematischen Wissenschaften 326, Springer, 2000, Theorem 1.6, p. 3, and §4.2,
  Theorem 4.5, pp. 119–122.
* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2,
  Theorem 2.1.
* D. Bertrand and D. Masser, *Linear forms in elliptic integrals*, Invent. Math. 58 (1980),
  283–288.
* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), ch. 4, §4.3, Theorem 4.19.
-/

public section

open Module

namespace TauCeti.Baker

/-- The heart of Waldschmidt's Theorem 4.5. Let `y_τ` be complex numbers indexed by the
embeddings `τ : K →+* ℂ` of a number field with a `ℚ`-basis `b`. If `∑_τ τ(η) y_τ ∈ 𝓛` for every
`η ∈ K` and `y_σ` is algebraic, then `y = 0`. Otherwise one of the corollaries of the
Schneider–Lang criterion applies on the support `S` of `y`. -/
private theorem eq_zero_of_forall_sum_mul_mem_algebraicLogs {K ι : Type*} [Field K]
    [NumberField K] (b : Basis ι ℚ K) {σ : K →+* ℂ} {y : (K →+* ℂ) → ℂ}
    (hφ : ∀ η : K, ∑ τ, τ η * y τ ∈ algebraicLogs) (h : IsAlgebraic ℚ (y σ)) : y = 0 := by
  classical
  have : Finite ι := Module.Finite.finite_basis b
  have := Fintype.ofFinite ι
  by_contra hy
  obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.1 hy
  -- The embeddings with `y τ ≠ 0` index the coordinates of `ℂ^S`.
  let S := {τ : K →+* ℂ // y τ ≠ 0}
  have hcard : Fintype.card (K →+* ℂ) = Fintype.card ι := by
    rw [NumberField.Embeddings.card K ℂ, finrank_eq_card_basis b]
  have hS : Fintype.card S ≤ Fintype.card ι := hcard ▸ Fintype.card_subtype_le _
  have halg (τ : K →+* ℂ) (a : K) : IsAlgebraic ℚ (τ a) :=
    (Algebra.IsAlgebraic.isAlgebraic a).algHom τ.toRatAlgHom
  have : NeZero (Fintype.card S) := ⟨(Fintype.card_pos_iff.2 ⟨⟨τ₀, hτ₀⟩⟩).ne'⟩
  -- For an enumeration `e` of `S`, the points `x_i = (τ(bᵢ))_{τ ∈ S}` are `ℚ`-independent, the
  -- points `w_μ = (y_τ τ(μ))_{τ ∈ S}` span `ℂ^S` by Dedekind's independence of characters, and
  -- `x_i · w_μ = ∑_τ τ(bᵢ μ) y_τ` lies in `𝓛`.
  have hx {m : ℕ} [NeZero m] (e : Fin m ≃ S) :
      LinearIndependent ℚ fun i v ↦ (e v : K →+* ℂ) (b i) :=
    b.linearIndependent.map' (RingHom.pi fun v ↦ (e v : K →+* ℂ)).toRatAlgHom.toLinearMap <|
      LinearMap.ker_eq_bot.2 <| RingHom.pi_injective _ fun v ↦ (e v : K →+* ℂ).injective
  have hw {m : ℕ} (e : Fin m ≃ S) :
      Submodule.span ℂ (Set.range fun (μ : K) v ↦ y (e v) * (e v : K →+* ℂ) μ) = ⊤ :=
    span_range_mul_monoidHom_apply_eq_top (f := fun v ↦ (e v : K →+* ℂ).toMonoidHom)
      (fun v w h ↦ e.injective <| Subtype.val_injective <| RingHom.toMonoidHom_injective h)
      fun v ↦ (e v).property
  have hexp {m : ℕ} (e : Fin m ≃ S) (i : ι) (μ : K) : IsAlgebraic ℚ
      (Complex.exp (∑ v, (e v : K →+* ℂ) (b i) * (y (e v) * (e v : K →+* ℂ) μ))) := by
    rw [e.sum_comp fun t : S ↦ (t : K →+* ℂ) (b i) * (y t * (t : K →+* ℂ) μ),
      Finset.sum_subtype_eq_sum_of_mem (p := fun τ ↦ y τ ≠ 0) Finset.univ
        (fun _ _ ↦ Finset.mem_univ _) (fun τ ↦ τ (b i) * (y τ * τ μ))
        (fun τ _ hτ ↦ by simp [not_not.mp hτ]),
      ← mem_algebraicLogs]
    simpa only [map_mul, mul_comm, mul_left_comm, mul_assoc] using hφ (b i * μ)
  by_cases hσ : y σ = 0
  · -- `σ ∉ S`, so `#S < [K : ℚ]`: the corollary for `d₀ = 0` applies.
    have hlt : Fintype.card S < Fintype.card ι :=
      hcard ▸ Fintype.card_subtype_lt (x := σ) (by simpa using hσ)
    let e := (Fintype.equivFin S).symm
    obtain ⟨i, μ, ht⟩ := SchneiderLang.exists_transcendental_exp_of_span_eq_top hlt _
      (fun i v ↦ halg _ _) (hx e) _ (hw e)
    exact ht (hexp e i μ)
  · -- `σ ∈ S`: enumerate `S` starting from `σ`, whose coordinates `y_σ σ(μ)` are algebraic, and
    -- apply the corollary for `d₀ = 1`.
    let e₁ := (Fintype.equivFin S).symm
    let e := (Equiv.swap 0 (e₁.symm ⟨σ, hσ⟩)).trans e₁
    have he : (e 0 : K →+* ℂ) = σ := by simp [e]
    obtain ⟨i, μ, ht⟩ := SchneiderLang.exists_transcendental_exp_of_isAlgebraic_coord hS _
      (fun i v ↦ halg _ _) (hx e) _ (hw e) (fun μ ↦ by rw [he]; exact h.mul (halg σ μ))
    exact ht (hexp e i μ)

/-- **Waldschmidt's Theorem 4.5.** Let `K` be a number field, given as a field of characteristic
zero with a finite basis `b` over `ℚ`, let `σ : K →+* ℂ` be an embedding, and let `ℓᵢ ∈ 𝓛` be
logarithms of algebraic numbers. If `∑ᵢ σ(bᵢ) ℓᵢ` is algebraic, then every `ℓᵢ` vanishes. -/
theorem eq_zero_of_isAlgebraic_sum_mul {K ι : Type*} [Field K] [CharZero K] [Fintype ι]
    {σ : K →+* ℂ} {b : Basis ι ℚ K} {l : ι → ℂ} (hl : ∀ i, l i ∈ algebraicLogs)
    (h : IsAlgebraic ℚ (∑ i, σ (b i) * l i)) : l = 0 := by
  have : FiniteDimensional ℚ K := b.finiteDimensional_of_finite
  have : NumberField K := ⟨⟩
  -- `y_τ = ∑ᵢ τ(bᵢ) ℓᵢ` vanishes, since `∑_τ τ(η) y_τ = ∑ᵢ Tr(η bᵢ) ℓᵢ ∈ 𝓛` for every `η`.
  have hy := eq_zero_of_forall_sum_mul_mem_algebraicLogs b
    (fun η ↦ Finset.univ.sum_trace_mul_mul_eq_sum_embeddings b l η ▸
      sum_ratCast_mul_mem_algebraicLogs _ fun i _ ↦ hl i) h
  -- The conjugate vectors of `b` are linearly independent over `ℂ`, so `ℓ = 0`.
  ext j
  refine Fintype.linearIndependent_iff.1
    (NumberField.linearIndependent_canonicalEmbedding_comp_iff.2 b.linearIndependent) l
    (funext fun τ ↦ ?_) j
  simpa [NumberField.canonicalEmbedding.apply_at, mul_comm] using congrFun hy τ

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
    simpa [a, Rat.smul_def] using congrArg (fun x : F ↦ (x : ℂ)) (b.sum_repr (a i)).symm
  -- Then `∑ᵢ βᵢ λᵢ = ∑ₖ bₖ ℓₖ` with `ℓₖ = ∑ᵢ cᵢₖ λᵢ ∈ 𝓛`, so every `ℓₖ` vanishes.
  have hsum : ∑ k, algebraMap F ℂ (b k) * ∑ i, (b.repr (a i) k : ℂ) * l i =
      ∑ i, β i * l i := by
    simp_rw [hab, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [IntermediateField.algebraMap_apply]
    ring
  have hℓ := eq_zero_of_isAlgebraic_sum_mul (σ := algebraMap F ℂ) (b := b)
    (fun k ↦ sum_ratCast_mul_mem_algebraicLogs _ fun i _ ↦ hl i) (hsum ▸ halg)
  -- By the independence of the `λᵢ`, every `cᵢₖ` vanishes.
  have hc (i : ι) (k) : b.repr (a i) k = 0 := by
    refine Fintype.linearIndependent_iff.1 hind (fun i ↦ b.repr (a i) k) ?_ i
    simpa [Rat.smul_def] using congrFun hℓ k
  ext i
  simp [hab, hc]

/-- **Baker's theorem** (Waldschmidt, Theorem 1.6; Baker, Theorem 2.1). If `λ₁, …, λₙ ∈ 𝓛` are
linearly independent over `ℚ` and `β₀ + β₁λ₁ + ⋯ + βₙλₙ = 0` with algebraic `β₀, β₁, …, βₙ`, then
`β₀` and every `βᵢ` vanish. The independence over `ℚ` is needed: `2 log 2 - log 4 = 0`. -/
theorem eq_zero_of_add_sum_mul_eq_zero {ι : Type*} [Fintype ι] {l : ι → ℂ}
    (hl : ∀ i, l i ∈ algebraicLogs) (hind : LinearIndependent ℚ l) {β₀ : ℂ} {β : ι → ℂ}
    (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i, IsAlgebraic ℚ (β i)) (h : β₀ + ∑ i, β i * l i = 0) :
    β₀ = 0 ∧ ∀ i, β i = 0 := by
  have hβ0 : β = 0 := by
    by_contra hne
    refine transcendental_sum_mul_of_linearIndependent hl hind hβ hne ?_
    rw [eq_neg_of_add_eq_zero_right h]
    exact hβ₀.neg
  subst hβ0
  simpa using h

/-- **Baker's theorem** for a family indexed by a finite set: if `λᵢ ∈ 𝓛` for `i ∈ s` are
linearly independent over `ℚ` and `β₀ + ∑_{i ∈ s} βᵢλᵢ = 0` with algebraic `β₀` and `βᵢ`, then `β₀`
and every `βᵢ` with `i ∈ s` vanish. -/
theorem eq_zero_of_add_sum_mul_eq_zero_of_linearIndepOn {ι : Type*} {s : Finset ι} {l : ι → ℂ}
    (hl : ∀ i ∈ s, l i ∈ algebraicLogs) (hind : LinearIndepOn ℚ l (s : Set ι)) {β₀ : ℂ}
    {β : ι → ℂ} (hβ₀ : IsAlgebraic ℚ β₀) (hβ : ∀ i ∈ s, IsAlgebraic ℚ (β i))
    (h : β₀ + ∑ i ∈ s, β i * l i = 0) : β₀ = 0 ∧ ∀ i ∈ s, β i = 0 := by
  obtain ⟨h₀, hs⟩ := eq_zero_of_add_sum_mul_eq_zero (l := fun i : s ↦ l i)
    (β := fun i : s ↦ β i) (fun i ↦ hl i i.property) hind hβ₀ (fun i ↦ hβ i i.property)
    (by rwa [Finset.sum_coe_sort s fun i ↦ β i * l i])
  exact ⟨h₀, fun i hi ↦ hs ⟨i, hi⟩⟩

/-- **Baker's theorem** (Waldschmidt, Theorem 1.6), as linear independence. If
`λ₁, …, λₙ ∈ 𝓛` are linearly independent over `ℚ`, then `1, λ₁, …, λₙ` are linearly independent
over the algebraic numbers `integralClosure ℚ ℂ`. -/
theorem linearIndependent_cons_one_of_linearIndependent_rat {n : ℕ} (l : Fin n → ℂ)
    (hl : ∀ i, l i ∈ algebraicLogs) (hind : LinearIndependent ℚ l) :
    LinearIndependent (integralClosure ℚ ℂ) (Fin.cons (1 : ℂ) l : Fin (n + 1) → ℂ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Subalgebra.smul_def,
    smul_eq_mul, mul_one] at hg
  obtain ⟨h0, hsucc⟩ := eq_zero_of_add_sum_mul_eq_zero hl hind (g 0).property.isAlgebraic
    (fun i ↦ (g i.succ).property.isAlgebraic) hg
  exact Fin.cases (Subtype.ext h0) fun i ↦ Subtype.ext (hsucc i)

end TauCeti.Baker
