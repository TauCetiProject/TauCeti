/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.FiniteSpectrum
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Minimal projections and central decompositions of matrix `⋆`-subalgebras

Let `𝒜` be a unital `⋆`-subalgebra of the complex matrix algebra `Matrix m m ℂ` over a finite
index type `m`. This file develops the projection decomposition used to factor `𝒜` into simple
matrix blocks without introducing a Wedderburn isomorphism or changing coordinates:

* A nonzero star projection `f ∈ 𝒜` is *minimal* (`StarSubalgebra.IsMinimalProj`) when its only
  subprojections in `𝒜` are `0` and `f`. Every nonzero star projection in `𝒜` dominates a minimal
  one (`StarSubalgebra.exists_minimal_isStarProjection_le`), and every corner `f * a * f` with
  `a ∈ 𝒜` is a scalar multiple of `f` (`StarSubalgebra.exists_smul_eq_of_isMinimalProj`).
* A nonzero central star projection `e ∈ 𝒜` is *minimal central*
  (`StarSubalgebra.IsMinimalCentralProj`) when its only central subprojections in `𝒜` are `0` and
  `e`. The unit decomposes as a finite sum of pairwise orthogonal minimal central projections
  (`StarSubalgebra.exists_minimal_centralProj_sum_eq_one`).
* For a minimal central projection `e ∈ 𝒜` and a minimal projection `f ∈ 𝒜` with `f * e = f`,
  there is a nonempty finite family of partial isometries `v i ∈ 𝒜` with
  `(v i)ᴴ * v j = δ_{ij} f` and `∑ i, v i * (v i)ᴴ = e`
  (`StarSubalgebra.exists_partialIsometry_of_isMinimalCentralProj`).

These partial isometries supply the matrix-unit factorization of `𝒜 e` used in the adjacent-
boundary enlargement argument (following Bravyi–Poulin–Terhal) for commuting-projector codes.

## Main definitions

* `StarSubalgebra.IsMinimalProj`: minimal nonzero star projection in a matrix `⋆`-subalgebra.
* `StarSubalgebra.IsMinimalCentralProj`: minimal nonzero central star projection in a matrix
  `⋆`-subalgebra.

## Main results

* `StarSubalgebra.exists_minimal_isStarProjection_le`
* `StarSubalgebra.exists_minimal_centralProj_sum_eq_one`
* `StarSubalgebra.exists_smul_eq_of_isMinimalProj`
* `StarSubalgebra.exists_partialIsometry_of_isMinimalCentralProj`

## References

* K. R. Davidson, *C\*-Algebras by Example*, Fields Institute Monographs 6, AMS (1996), §III.1.
* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, proof of Lemma 1.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace StarSubalgebra

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A nonzero star projection `f ∈ 𝒜` is **minimal** if its only star subprojections in `𝒜` are
`0` and `f`. -/
@[expose]
def IsMinimalProj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) (f : Matrix m m ℂ) : Prop :=
  f ∈ 𝒜 ∧ IsStarProjection f ∧ f ≠ 0 ∧
    ∀ q ∈ 𝒜, IsStarProjection q → q * f = q → q = 0 ∨ q = f

/-- A nonzero central star projection `e ∈ 𝒜` is **minimal central** if its only central star
subprojections in `𝒜` are `0` and `e`. -/
@[expose]
def IsMinimalCentralProj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) (e : Matrix m m ℂ) : Prop :=
  e ∈ 𝒜 ∧ IsStarProjection e ∧ e ≠ 0 ∧ (∀ a ∈ 𝒜, Commute e a) ∧
    ∀ q ∈ 𝒜, IsStarProjection q → (∀ a ∈ 𝒜, Commute q a) → q * e = q → q = 0 ∨ q = e

omit [DecidableEq m] in
/-- If `q` and `p` are star projections with `q * p = q`, then `p * q = q`. -/
private theorem mul_eq_of_mul_eq_left {p q : Matrix m m ℂ} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : q * p = q) : p * q = q := by
  have := congrArg star h
  simpa [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using this

omit [DecidableEq m] in
/-- If `q` and `p` are star projections with `q * p = q` and `q ≠ p`, then `q.rank < p.rank`. -/
private theorem rank_lt_of_isStarProjection_mul_eq_left {p q : Matrix m m ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = q) (hne : q ≠ p) :
    q.rank < p.rank := by
  have hsub : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp hqp
  have htr : ((p.rank : ℂ)) = (q.rank : ℂ) + ((p - q).rank : ℂ) := by
    rw [← IsIdempotentElem.trace_eq_rank hp.isIdempotentElem,
      ← IsIdempotentElem.trace_eq_rank hq.isIdempotentElem,
      ← IsIdempotentElem.trace_eq_rank hsub.isIdempotentElem, ← trace_add, add_sub_cancel]
  have hrank : p.rank = q.rank + (p - q).rank := by exact_mod_cast htr
  have hpos : 0 < (p - q).rank := by
    by_contra h0
    have htr0 : (p - q).trace = 0 := by
      rw [IsIdempotentElem.trace_eq_rank hsub.isIdempotentElem, Nat.eq_zero_of_not_pos h0,
        Nat.cast_zero]
    have hsub0 : p - q = 0 := (IsIdempotentElem.trace_eq_zero_iff hsub.isIdempotentElem).1 htr0
    exact hne (sub_eq_zero.1 hsub0).symm
  omega

/-- Every nonzero star projection in `𝒜` dominates a minimal star projection in `𝒜`. -/
theorem exists_minimal_isStarProjection_le (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {p : Matrix m m ℂ} (hp_mem : p ∈ 𝒜) (hp : IsStarProjection p) (hp_ne : p ≠ 0) :
    ∃ f, 𝒜.IsMinimalProj f ∧ f * p = f := by
  suffices h : ∀ n, ∀ p : Matrix m m ℂ, p.rank = n → p ∈ 𝒜 → IsStarProjection p → p ≠ 0 →
      ∃ f, 𝒜.IsMinimalProj f ∧ f * p = f from h p.rank p rfl hp_mem hp hp_ne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hr hp_mem hp hp_ne
    by_cases hmin : ∀ q ∈ 𝒜, IsStarProjection q → q * p = q → q = 0 ∨ q = p
    · exact ⟨p, ⟨hp_mem, hp, hp_ne, hmin⟩, hp.isIdempotentElem.eq⟩
    · push Not at hmin
      obtain ⟨q, hq_mem, hq, hqp, hq_ne0, hq_nep⟩ := hmin
      have hlt : q.rank < n := hr ▸ rank_lt_of_isStarProjection_mul_eq_left hp hq hqp hq_nep
      obtain ⟨f, hf, hfq⟩ := ih q.rank hlt q rfl hq_mem hq hq_ne0
      exact ⟨f, hf, by rw [← hfq, Matrix.mul_assoc, hqp]⟩

private theorem append_central_proj_orth {m : Type*} [Fintype m]
    {p q : Matrix m m ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = q)
    {r₁ r₂ : ℕ} {e₁ : Fin r₁ → Matrix m m ℂ} {e₂ : Fin r₂ → Matrix m m ℂ}
    (he₁ : ∀ i, IsStarProjection (e₁ i)) (he₂ : ∀ i, IsStarProjection (e₂ i))
    (ho₁ : ∀ i j, i ≠ j → e₁ i * e₁ j = 0) (ho₂ : ∀ i j, i ≠ j → e₂ i * e₂ j = 0)
    (hle₁ : ∀ i, e₁ i * q = e₁ i) (hle₂ : ∀ i, e₂ i * (p - q) = e₂ i) :
    ∀ i j : Fin (r₁ + r₂), i ≠ j → Fin.append e₁ e₂ i * Fin.append e₁ e₂ j = 0 := by
  have hsub : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp hqp
  have hq_sub : q * (p - q) = 0 := by rw [Matrix.mul_sub, hqp, hq.isIdempotentElem.eq, sub_self]
  have hsub_q : (p - q) * q = 0 := by
    rw [Matrix.sub_mul, mul_eq_of_mul_eq_left hp hq hqp, hq.isIdempotentElem.eq, sub_self]
  intro i j
  refine Fin.addCases (fun i => Fin.addCases (fun j hij => ?_) (fun j _ => ?_) j)
    (fun i => Fin.addCases (fun j _ => ?_) (fun j hij => ?_) j) i
  · simp only [Fin.append_left]; exact ho₁ i j (fun h => hij (by subst h; rfl))
  · simp only [Fin.append_left, Fin.append_right]
    rw [← hle₁ i, ← mul_eq_of_mul_eq_left hsub (he₂ j) (hle₂ j),
      Matrix.mul_assoc, ← Matrix.mul_assoc q, hq_sub, Matrix.zero_mul, Matrix.mul_zero]
  · simp only [Fin.append_right, Fin.append_left]
    rw [← hle₂ i, ← mul_eq_of_mul_eq_left hq (he₁ j) (hle₁ j),
      Matrix.mul_assoc, ← Matrix.mul_assoc (p - q), hsub_q, Matrix.zero_mul, Matrix.mul_zero]
  · simp only [Fin.append_right]; exact ho₂ i j (fun h => hij (by subst h; rfl))

private theorem exists_minimal_centralProj_sum_eq (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) :
    ∀ n, ∀ p : Matrix m m ℂ, p.rank = n → p ∈ 𝒜 → IsStarProjection p →
      (∀ a ∈ 𝒜, Commute p a) →
      ∃ (r : ℕ) (e : Fin r → Matrix m m ℂ),
        (∀ i, 𝒜.IsMinimalCentralProj (e i)) ∧
        (∀ i j, i ≠ j → e i * e j = 0) ∧
        (∀ i, e i * p = e i) ∧
        ∑ i, e i = p := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hr hp_mem hp hp_cent
    by_cases hp0 : p = 0
    · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp [hp0]⟩
    by_cases hmin : ∀ q ∈ 𝒜, IsStarProjection q → (∀ a ∈ 𝒜, Commute q a) → q * p = q →
        q = 0 ∨ q = p
    · exact ⟨1, fun _ => p, fun _ => ⟨hp_mem, hp, hp0, hp_cent, hmin⟩,
        fun i j hij => (hij (Subsingleton.elim i j)).elim,
        fun _ => hp.isIdempotentElem.eq, by simp⟩
    · push Not at hmin
      obtain ⟨q, hq_mem, hq, hq_cent, hqp, hq_ne0, hq_nep⟩ := hmin
      have hsub : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp hqp
      have hsub_mul : (p - q) * p = p - q := by
        rw [Matrix.sub_mul, hp.isIdempotentElem.eq, hqp]
      have hq_lt : q.rank < n := hr ▸ rank_lt_of_isStarProjection_mul_eq_left hp hq hqp hq_nep
      have hsub_lt : (p - q).rank < n := hr ▸ rank_lt_of_isStarProjection_mul_eq_left hp hsub
        hsub_mul (fun h => hq_ne0 (by simpa using congrArg (p - ·) h))
      obtain ⟨r₁, e₁, he₁, ho₁, hle₁, hs₁⟩ := ih q.rank hq_lt q rfl hq_mem hq hq_cent
      obtain ⟨r₂, e₂, he₂, ho₂, hle₂, hs₂⟩ :=
        ih (p - q).rank hsub_lt (p - q) rfl (𝒜.sub_mem hp_mem hq_mem) hsub
          (fun a ha => (hp_cent a ha).sub_left (hq_cent a ha))
      refine ⟨r₁ + r₂, Fin.append e₁ e₂, ?_,
        append_central_proj_orth hp hq hqp (fun i => (he₁ i).2.1) (fun i => (he₂ i).2.1)
          ho₁ ho₂ hle₁ hle₂, ?_, by simp [Fin.sum_univ_add, hs₁, hs₂]⟩
      · intro i; refine Fin.addCases (fun i => by simpa using he₁ i)
          (fun j => by simpa using he₂ j) i
      · intro i; refine Fin.addCases
          (fun i => by simp only [Fin.append_left]; rw [← hle₁ i, Matrix.mul_assoc, hqp])
          (fun j => by simp only [Fin.append_right]; rw [← hle₂ j, Matrix.mul_assoc, hsub_mul]) i

/-- The identity of a matrix `⋆`-subalgebra decomposes as a finite sum of pairwise orthogonal
minimal central star projections. -/
theorem exists_minimal_centralProj_sum_eq_one (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) :
    ∃ (r : ℕ) (e : Fin r → Matrix m m ℂ),
      (∀ i, 𝒜.IsMinimalCentralProj (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      ∑ i, e i = 1 := by
  obtain ⟨r, e, he, ho, _, hs⟩ :=
    exists_minimal_centralProj_sum_eq 𝒜 (1 : Matrix m m ℂ).rank 1 rfl 𝒜.one_mem
      (IsStarProjection.one _) (fun a _ => Commute.one_left a)
  exact ⟨r, e, he, ho, hs⟩

/-- A spectral projection of a Hermitian element of `𝒜` lies in `𝒜`, since over finite spectrum
it is a polynomial in the element. -/
private theorem cfc_indicator_mem_of_isHermitian (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {x : Matrix m m ℂ} (hx_mem : x ∈ 𝒜) (hx : x.IsHermitian) (μ : ℝ) :
    cfc (Set.indicator {μ} (1 : ℝ → ℝ)) x ∈ 𝒜 := by
  classical
  have hspec : spectrum ℝ x ⊆ (Finset.univ.image hx.eigenvalues : Set ℝ) := by
    rw [hx.spectrum_real_eq_range_eigenvalues, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [TauCeti.cfc_eq_sum_smul_aeval_lagrangeBasis _ hspec hx.isSelfAdjoint]
  refine 𝒜.sum_mem fun ν _ => ?_
  have hpoly : ∀ p : Polynomial ℝ, Polynomial.aeval x p ∈ 𝒜 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact 𝒜.add_mem hp hq
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]
      have : (r : ℂ) • (1 : Matrix m m ℂ) ∈ 𝒜 := 𝒜.smul_mem 𝒜.one_mem _
      have hsmul : r • (1 : Matrix m m ℂ) = (r : ℂ) • 1 := by ext i j; simp
      rw [hsmul]
      exact 𝒜.mul_mem this (𝒜.pow_mem hx_mem k)
  have hreal : Set.indicator {μ} (1 : ℝ → ℝ) ν •
      Polynomial.aeval x (Lagrange.basis (Finset.univ.image hx.eigenvalues) id ν) =
      ((Set.indicator {μ} (1 : ℝ → ℝ) ν : ℝ) : ℂ) •
      Polynomial.aeval x (Lagrange.basis (Finset.univ.image hx.eigenvalues) id ν) := by
    ext i j; simp
  rw [hreal]
  exact 𝒜.smul_mem (hpoly _) _

private theorem mul_cfc_indicator_eq_smul {x : Matrix m m ℂ} (hx : x.IsHermitian) (μ₀ : ℝ) :
    x * cfc (Set.indicator {μ₀} (1 : ℝ → ℝ)) x = μ₀ • cfc (Set.indicator {μ₀} (1 : ℝ → ℝ)) x := by
  have hc (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ x) :=
    (hx.spectrum_real_eq_range_eigenvalues ▸ Set.finite_range hx.eigenvalues).continuousOn g
  calc x * cfc (Set.indicator {μ₀} (1 : ℝ → ℝ)) x
      = cfc (fun t : ℝ => t) x * cfc (Set.indicator {μ₀} (1 : ℝ → ℝ)) x := by
          rw [cfc_id' ℝ x hx.isSelfAdjoint]
    _ = cfc (fun t : ℝ => t * Set.indicator {μ₀} (1 : ℝ → ℝ) t) x :=
          (cfc_mul _ _ x (hc _) (hc _)).symm
    _ = cfc (fun t : ℝ => μ₀ * Set.indicator {μ₀} (1 : ℝ → ℝ) t) x :=
          cfc_congr fun t _ => by by_cases ht : t = μ₀ <;> simp [ht]
    _ = μ₀ • cfc (Set.indicator {μ₀} (1 : ℝ → ℝ)) x := cfc_const_mul μ₀ _ x (hc _)

private theorem exists_smul_eq_of_isMinimalProj_of_isHermitian
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {f h : Matrix m m ℂ} (hf : 𝒜.IsMinimalProj f)
    (hh_mem : h ∈ 𝒜) (hh : h.IsHermitian) :
    ∃ r : ℝ, f * h * f = (r : ℂ) • f := by
  classical
  set x := f * h * f with hx_def
  have hx_mem : x ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hf.1 hh_mem) hf.1
  have hx_herm : x.IsHermitian := by
    rw [IsHermitian, hx_def, conjTranspose_mul, conjTranspose_mul, hh.eq,
      show fᴴ = f from hf.2.1.isSelfAdjoint.star_eq, Matrix.mul_assoc]
  have hcomm_f : Commute f x := by
    rw [Commute, SemiconjBy, hx_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc f f, hf.2.1.isIdempotentElem.eq]
  set s := Finset.univ.image hx_herm.eigenvalues
  set q : ℝ → Matrix m m ℂ := fun μ => cfc (Set.indicator {μ} (1 : ℝ → ℝ)) x
  have hsum_f : ∑ μ ∈ s, q μ * f = f := by
    rw [← Finset.sum_mul, show ∑ μ ∈ s, q μ = 1 from by
      simpa [s, q] using (hx_herm.sum_smul_cfc_indicator_eq_cfc (fun _ => 1)).trans
        (cfc_const_one ℝ x), Matrix.one_mul]
  obtain ⟨μ₀, -, hμ₀_ne⟩ : ∃ μ ∈ s, q μ * f ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf.2.2.1 (by rw [← hsum_f, Finset.sum_eq_zero hall])
  have hq_comm : Commute (q μ₀) f := (Commute.cfc_real hcomm_f.symm _).symm |> Commute.symm
  have hqf_proj : IsStarProjection (q μ₀ * f) :=
    ⟨by rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc f, hq_comm.symm.eq,
        Matrix.mul_assoc, hf.2.1.isIdempotentElem.eq, ← Matrix.mul_assoc,
        (TauCeti.isStarProjection_cfc_indicator x {μ₀}).isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul,
        (TauCeti.isStarProjection_cfc_indicator x {μ₀}).isSelfAdjoint.star_eq,
        hf.2.1.isSelfAdjoint.star_eq, hq_comm.symm.eq]⟩
  have hqf_eq : q μ₀ * f = f :=
    (hf.2.2.2 _ (𝒜.mul_mem (cfc_indicator_mem_of_isHermitian 𝒜 hx_mem hx_herm μ₀) hf.1) hqf_proj
      (by rw [Matrix.mul_assoc, hf.2.1.isIdempotentElem.eq])).resolve_left hμ₀_ne
  refine ⟨μ₀, ?_⟩
  calc x = x * (q μ₀ * f) := by
          rw [hqf_eq]; simp only [hx_def, Matrix.mul_assoc, hf.2.1.isIdempotentElem.eq]
    _ = (x * q μ₀) * f := (Matrix.mul_assoc _ _ _).symm
    _ = (μ₀ : ℂ) • f := by
          rw [mul_cfc_indicator_eq_smul hx_herm μ₀, smul_mul_assoc, hqf_eq]; ext i j; simp

/-- Every corner `f * a * f` of `𝒜` at a minimal star projection `f ∈ 𝒜` is a scalar multiple
of `f`. -/
theorem exists_smul_eq_of_isMinimalProj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {f a : Matrix m m ℂ} (hf : 𝒜.IsMinimalProj f) (ha : a ∈ 𝒜) :
    ∃ c : ℂ, f * a * f = c • f := by
  set h₁ : Matrix m m ℂ := (2 : ℂ)⁻¹ • (a + aᴴ)
  set h₂ : Matrix m m ℂ := ((-Complex.I) / 2) • (a - aᴴ)
  have hh₁_mem : h₁ ∈ 𝒜 := 𝒜.smul_mem (𝒜.add_mem ha (𝒜.star_mem' ha)) _
  have hh₂_mem : h₂ ∈ 𝒜 := 𝒜.smul_mem (𝒜.sub_mem ha (𝒜.star_mem' ha)) _
  have hh₁ : h₁.IsHermitian := by
    rw [IsHermitian]; simp [h₁, conjTranspose_smul, add_comm]
  have hh₂ : h₂.IsHermitian := by
    rw [IsHermitian]; simp [h₂, conjTranspose_smul, smul_sub, sub_eq_add_neg, add_comm, neg_div]
  have ha_eq : a = h₁ + Complex.I • h₂ := by
    ext i j
    simp only [h₁, h₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  obtain ⟨r₁, hr₁⟩ := exists_smul_eq_of_isMinimalProj_of_isHermitian 𝒜 hf hh₁_mem hh₁
  obtain ⟨r₂, hr₂⟩ := exists_smul_eq_of_isMinimalProj_of_isHermitian 𝒜 hf hh₂_mem hh₂
  refine ⟨r₁ + Complex.I * r₂, ?_⟩
  have hlin : f * a * f = f * h₁ * f + Complex.I • (f * h₂ * f) := by
    calc f * a * f = f * (h₁ + Complex.I • h₂) * f := by rw [← ha_eq]
      _ = f * h₁ * f + f * (Complex.I • h₂) * f := by rw [Matrix.mul_add, Matrix.add_mul]
      _ = f * h₁ * f + Complex.I • (f * h₂ * f) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hlin, hr₁, hr₂, smul_smul, ← add_smul]

omit [DecidableEq m] in
/-- From `xᴴ * x = c • f` with `x ≠ 0` and `f` a nonzero star projection, `c` is a strictly
positive real number. -/
private theorem exists_pos_real_of_conjTranspose_mul_self_eq_smul {x f : Matrix m m ℂ} {c : ℂ}
    (hf : IsStarProjection f) (hf_ne : f ≠ 0) (hx_ne : x ≠ 0) (h : xᴴ * x = c • f) :
    ∃ r : ℝ, 0 < r ∧ c = (r : ℂ) := by
  have hf_tr : f.trace = (f.rank : ℂ) := IsIdempotentElem.trace_eq_rank hf.isIdempotentElem
  have hf_rank_pos : 0 < f.rank := by
    by_contra h0
    have htr0 : f.trace = 0 := by
      rw [hf_tr, Nat.eq_zero_of_not_pos h0, Nat.cast_zero]
    exact hf_ne ((IsIdempotentElem.trace_eq_zero_iff hf.isIdempotentElem).1 htr0)
  have hx_tr : (xᴴ * x).trace = ∑ p, ∑ q, (Complex.normSq (x q p) : ℂ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simpa [mul_comm] using (Complex.mul_conj (x q p))
  have hx_pos : 0 < ∑ p, ∑ q, Complex.normSq (x q p) := by
    have hex : ∃ q p, x q p ≠ 0 := by
      by_contra hall; push Not at hall; exact hx_ne (Matrix.ext hall)
    obtain ⟨q₀, p₀, hqp⟩ := hex
    exact Finset.sum_pos' (fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _)
      ⟨p₀, Finset.mem_univ _, Finset.sum_pos' (fun q _ => Complex.normSq_nonneg _)
        ⟨q₀, Finset.mem_univ _, Complex.normSq_pos.2 hqp⟩⟩
  have htr_eq : ((∑ p, ∑ q, Complex.normSq (x q p) : ℝ) : ℂ) = c * (f.rank : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    rw [← hx_tr, h, trace_smul, hf_tr, smul_eq_mul]
  have hrank_neC : (f.rank : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf_rank_pos.ne'
  refine ⟨(∑ p, ∑ q, Complex.normSq (x q p)) / (f.rank : ℝ),
    div_pos hx_pos (Nat.cast_pos.2 hf_rank_pos), ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  exact eq_div_of_mul_eq hrank_neC htr_eq.symm

private theorem partialIsometry_sum_proj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : IsStarProjection f)
    {k : ℕ} (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_e : ∀ i, v i * e = v i) :
    let s := ∑ i, v i * (v i)ᴴ
    s ∈ 𝒜 ∧ IsStarProjection s ∧ s * e = s ∧ (∀ i, v i * f = v i) := by
  intro s
  have hv_f (i : Fin k) : v i * f = v i := by
    have h0 : (v i * f - v i)ᴴ * (v i * f - v i) = 0 := by
      simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.mul_assoc, show fᴴ = f from hf.isSelfAdjoint.star_eq]
      simp only [← Matrix.mul_assoc (v i)ᴴ (v i), hv_orth i i, ite_true,
        hf.isIdempotentElem.eq, sub_self]
    exact sub_eq_zero.1 (conjTranspose_mul_self_eq_zero.1 h0)
  have hs_mem : s ∈ 𝒜 := 𝒜.sum_mem fun i _ => 𝒜.mul_mem (hv_mem i) (𝒜.star_mem' (hv_mem i))
  have hs_herm : IsSelfAdjoint s := by
    rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [conjTranspose_mul]
  have hs_idem : IsIdempotentElem s := by
    rw [IsIdempotentElem]
    calc s * s = ∑ i, ∑ j, v i * ((v i)ᴴ * v j) * (v j)ᴴ := by
          simp only [s, Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]; exact Finset.sum_comm
      _ = ∑ i, v i * f * (v i)ᴴ := Finset.sum_congr rfl fun i _ => by simp [hv_orth]
      _ = s := by simp [s, hv_f]
  have hs_e : s * e = s := by
    simp only [s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, (he.2.2.2.1 (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq,
      ← Matrix.mul_assoc, hv_e i]
  exact ⟨hs_mem, ⟨hs_idem, hs_herm⟩, hs_e, hv_f⟩

private theorem partialIsometry_sum_eq_central (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_e : ∀ i, v i * e = v i)
    (hzero : ∀ a ∈ 𝒜, (e - ∑ i, v i * (v i)ᴴ) * a * f = 0) :
    ∑ i, v i * (v i)ᴴ = e := by
  set s := ∑ i, v i * (v i)ᴴ
  obtain ⟨hs_mem, hs_proj, hs_e, hv_f⟩ := partialIsometry_sum_proj 𝒜 he hf.2.1 v hv_mem hv_orth hv_e
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.2.1 hs_e
  have hse : e * s = s := mul_eq_of_mul_eq_left he.2.1 hs_proj hs_e
  have hkill (b : Matrix m m ℂ) (hb : b ∈ 𝒜) : (e - s) * b * s = 0 := by
    simp only [s, Matrix.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hstep : (e - s) * b * (v i * (v i)ᴴ) = ((e - s) * (b * v i) * f) * (v i)ᴴ := by
      simp only [Matrix.mul_assoc, hv_f i]
    rw [hstep, hzero _ (𝒜.mul_mem hb (hv_mem i)), Matrix.zero_mul]
  have hs_cent : ∀ a ∈ 𝒜, Commute s a := fun a ha => by
    have h1 : (e - s) * a * s = 0 := hkill a ha
    have h2 : s * a * (e - s) = 0 := by
      simpa [conjTranspose_mul, show sᴴ = s from hs_proj.isSelfAdjoint.star_eq,
        show (e - s)ᴴ = e - s from hes_proj.isSelfAdjoint.star_eq, Matrix.mul_assoc] using
        congrArg conjTranspose (hkill aᴴ (𝒜.star_mem' ha))
    have hl : s * a = s * a * s := by
      have : s * a * e = s * a * s := sub_eq_zero.1 (by simpa [Matrix.mul_sub] using h2)
      rwa [Matrix.mul_assoc, ← (he.2.2.2.1 a ha).eq, ← Matrix.mul_assoc, hs_e] at this
    have hr : a * s = s * a * s := by
      have : e * a * s = s * a * s := sub_eq_zero.1 (by simpa [Matrix.sub_mul] using h1)
      rwa [(he.2.2.2.1 a ha).eq, Matrix.mul_assoc, hse] at this
    exact hl.trans hr.symm
  have hs_ne : s ≠ 0 := fun hs0 => by
    have : (v ⟨0, hk⟩)ᴴ * s * v ⟨0, hk⟩ = f := by
      simp [s, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, hv_orth, hv_f]
    rw [hs0, Matrix.mul_zero, Matrix.zero_mul] at this
    exact hf.2.2.1 this.symm
  exact (he.2.2.2.2 s hs_mem hs_proj hs_cent hs_e).resolve_left hs_ne

omit [DecidableEq m] in
/-- Adding a partial isometry `w` with `wᴴ * w = f ≠ 0` orthogonal to `s` strictly decreases
the rank of `e - s`. -/
private theorem partialIsometry_rank_lt_step {e f s w : Matrix m m ℂ}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hf_ne : f ≠ 0)
    (hs : IsStarProjection s) (hs_e : s * e = s) (hww : wᴴ * w = f)
    (hwf : w * f = w) (_hwe : w * e = w) (hsw : s * (w * wᴴ) = 0)
    (hww_e : w * wᴴ * e = w * wᴴ) :
    (e - (s + w * wᴴ)).rank < (e - s).rank := by
  have hse : e * s = s := mul_eq_of_mul_eq_left he hs hs_e
  have hes_proj : IsStarProjection (e - s) := hs.sub_of_mul_eq_left he hs_e
  have hww_proj : IsStarProjection (w * wᴴ) :=
    ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc wᴴ, hww, ← mul_assoc, hwf],
     by rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]⟩
  have hws : (w * wᴴ) * s = 0 := by
    simpa [conjTranspose_mul, show sᴴ = s from hs.isSelfAdjoint.star_eq] using
      congrArg conjTranspose hsw
  have hnew_proj : IsStarProjection (s + w * wᴴ) :=
    ⟨by rw [IsIdempotentElem, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        hs.isIdempotentElem.eq, hww_proj.isIdempotentElem.eq, hsw, hws, add_zero, zero_add],
     hs.isSelfAdjoint.add hww_proj.isSelfAdjoint⟩
  have hmul : (e - (s + w * wᴴ)) * (e - s) = e - (s + w * wᴴ) := by
    calc (e - (s + w * wᴴ)) * (e - s)
        = e * e - e * s - (s * e + w * wᴴ * e) + (s * s + w * wᴴ * s) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul]; abel
      _ = e - (s + w * wᴴ) := by
            rw [he.isIdempotentElem.eq, hse, hs_e, hww_e, hs.isIdempotentElem.eq, hws]; abel
  refine rank_lt_of_isStarProjection_mul_eq_left hes_proj
    (hnew_proj.sub_of_mul_eq_left he (by rw [Matrix.add_mul, hs_e, hww_e])) hmul fun heq => ?_
  have hww0 : w * wᴴ = 0 := by
    simpa [sub_self, sub_add_eq_sub_sub, sub_sub_cancel] using congrArg (fun M => e - s - M) heq
  refine hf_ne ?_
  have : wᴴ * (w * wᴴ) * w = f := by
    rw [← Matrix.mul_assoc, hww, Matrix.mul_assoc, hww, hf.isIdempotentElem.eq]
  rw [hww0, Matrix.mul_zero, Matrix.zero_mul] at this; exact this.symm

/-- Given a partial isometry family `v : Fin k → 𝒜` with `(v i)ᴴ * v j = δ_{ij} f` and
`s = ∑ i, v i * (v i)ᴴ` strictly below `e`, the inductive step extends `v` by one partial isometry
or proves `s = e`. -/
private theorem partialIsometry_step (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    (hfe : f * e = f)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0)
    (hv_e : ∀ i, v i * e = v i) :
    let s := ∑ i, v i * (v i)ᴴ
    s = e ∨ ∃ w ∈ 𝒜, wᴴ * w = f ∧ w * e = w ∧
      (∀ i, (v i)ᴴ * w = 0) ∧ (∀ i, wᴴ * v i = 0) ∧
      (e - (s + w * wᴴ)).rank < (e - s).rank := by
  intro s
  by_cases hzero : ∀ a ∈ 𝒜, (e - s) * a * f = 0
  · exact Or.inl (partialIsometry_sum_eq_central 𝒜 he hf hk v hv_mem hv_orth hv_e hzero)
  right; push Not at hzero
  obtain ⟨hs_mem, hs_proj, hs_e, hv_f⟩ := partialIsometry_sum_proj 𝒜 he hf.2.1 v hv_mem hv_orth hv_e
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.2.1 hs_e
  obtain ⟨a, ha, hx_ne⟩ := hzero
  set x := (e - s) * a * f
  have hxx : xᴴ * x = f * (aᴴ * (e - s) * a) * f := by
    simp only [x, conjTranspose_mul, show fᴴ = f from hf.2.1.isSelfAdjoint.star_eq,
      show (e - s)ᴴ = e - s from hes_proj.isSelfAdjoint.star_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (e - s) (e - s), hes_proj.isIdempotentElem.eq]
  obtain ⟨c, hc⟩ := 𝒜.exists_smul_eq_of_isMinimalProj hf
    (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' ha) (𝒜.sub_mem he.1 hs_mem)) ha)
  obtain ⟨r, hr_pos, rfl⟩ := exists_pos_real_of_conjTranspose_mul_self_eq_smul
    hf.2.1 hf.2.2.1 hx_ne (hxx.trans hc)
  set w : Matrix m m ℂ := ((Real.sqrt r : ℂ)⁻¹) • x
  have hw_mem : w ∈ 𝒜 := 𝒜.smul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.sub_mem he.1 hs_mem) ha) hf.1) _
  have hww : wᴴ * w = f := by
    have hr0 : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr_pos).ne'
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hr_pos.le
    have hsc : (Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹ * (r : ℂ) = 1 := by
      rw [← hsq]; field_simp
    calc wᴴ * w = ((Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹) • (xᴴ * x) := by
          simp [w, conjTranspose_smul, smul_smul]
      _ = f := by rw [hxx.trans hc, smul_smul, hsc, one_smul]
  have hvw (i : Fin k) : (v i)ᴴ * w = 0 := by
    have hev : e * (v i)ᴴ = (v i)ᴴ := by
      simpa [conjTranspose_mul, show eᴴ = e from he.2.1.isSelfAdjoint.star_eq] using
        congrArg conjTranspose (hv_e i)
    have hfv : f * (v i)ᴴ = (v i)ᴴ := by
      simpa [conjTranspose_mul, show fᴴ = f from hf.2.1.isSelfAdjoint.star_eq] using
        congrArg conjTranspose (hv_f i)
    have hves : (v i)ᴴ * (e - s) = 0 := by
      rw [Matrix.mul_sub, (he.2.2.2.1 (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq, hev]
      simp [s, Finset.mul_sum, ← Matrix.mul_assoc, hv_orth, hfv]
    simp only [w, Matrix.mul_smul, x, ← Matrix.mul_assoc, hves, Matrix.zero_mul, smul_zero]
  have hwe : w * e = w := by simp [w, x, Matrix.mul_assoc, hfe]
  have hww_e : w * wᴴ * e = w * wᴴ := by
    rw [Matrix.mul_assoc, (he.2.2.2.1 wᴴ (𝒜.star_mem' hw_mem)).symm.eq, ← Matrix.mul_assoc, hwe]
  exact ⟨w, hw_mem, hww, hwe, hvw,
    fun i => by simpa [conjTranspose_mul] using congrArg conjTranspose (hvw i),
    partialIsometry_rank_lt_step he.2.1 hf.2.1 hf.2.2.1 hs_proj hs_e hww
      (by simp [w, x, Matrix.mul_assoc, hf.2.1.isIdempotentElem.eq]) hwe
      (by simp [s, Finset.sum_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (v _)ᴴ w, hvw]) hww_e⟩

/-- For a minimal central projection `e ∈ 𝒜` and a minimal projection `f ∈ 𝒜` with `f * e = f`,
there is a nonempty finite family of partial isometries `v : Fin k → Matrix m m ℂ` in `𝒜` such
that `(v i)ᴴ * v j = δ_{ij} f` and `∑ i, v i * (v i)ᴴ = e`. -/
theorem exists_partialIsometry_of_isMinimalCentralProj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    (hfe : f * e = f) :
    ∃ (k : ℕ) (v : Fin k → Matrix m m ℂ), 0 < k ∧
      (∀ i, v i ∈ 𝒜) ∧
      (∀ i j, (v i)ᴴ * v j = if i = j then f else 0) ∧
      ∑ i, v i * (v i)ᴴ = e := by
  suffices h : ∀ n, ∀ (k : ℕ) (v : Fin k → Matrix m m ℂ),
      (e - ∑ i, v i * (v i)ᴴ).rank = n → 0 < k → (∀ i, v i ∈ 𝒜) →
      (∀ i j, (v i)ᴴ * v j = if i = j then f else 0) → (∀ i, v i * e = v i) →
      ∃ (k' : ℕ) (v' : Fin k' → Matrix m m ℂ), 0 < k' ∧ (∀ i, v' i ∈ 𝒜) ∧
        (∀ i j, (v' i)ᴴ * v' j = if i = j then f else 0) ∧ ∑ i, v' i * (v' i)ᴴ = e by
    have h0_orth : ∀ i j : Fin 1, (f)ᴴ * f = if i = j then f else 0 := fun i j => by
      simp [show fᴴ = f from hf.2.1.isSelfAdjoint.star_eq, hf.2.1.isIdempotentElem.eq,
        Subsingleton.elim i j]
    exact h (e - ∑ _ : Fin 1, f * fᴴ).rank 1 (fun _ => f) rfl Nat.one_pos
      (fun _ => hf.1) h0_orth (fun _ => hfe)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k v hr hk hv_mem hv_orth hv_e
    rcases partialIsometry_step 𝒜 he hf hfe hk v hv_mem hv_orth hv_e with hdone |
      ⟨w, hw_mem, hww, hwe, hvw, hwv, hlt⟩
    · exact ⟨k, v, hk, hv_mem, hv_orth, hdone⟩
    · let v' : Fin (k + 1) → Matrix m m ℂ := Fin.snoc v w
      have hsum_snoc : ∑ i : Fin (k + 1), v' i * (v' i)ᴴ = (∑ i, v i * (v i)ᴴ) + w * wᴴ := by
        rw [Fin.sum_univ_castSucc]
        simp [v']
      have hlt' : (e - ∑ i : Fin (k + 1), v' i * (v' i)ᴴ).rank < n := by
        rw [hsum_snoc, ← hr]; exact hlt
      refine ih _ hlt' (k + 1) v' rfl (Nat.succ_pos k) ?_ ?_ ?_
      · intro i; refine Fin.lastCases ?_ ?_ i <;> simp [v', hw_mem, hv_mem]
      · intro i j
        refine Fin.lastCases (Fin.lastCases ?_ (fun j => ?_) j)
          (fun i => Fin.lastCases ?_ (fun j => ?_) j) i
        · simp [v', hww]
        · simp [v', hwv j, (Fin.castSucc_ne_last j).symm]
        · simp [v', hvw i, Fin.castSucc_ne_last]
        · simp [v', hv_orth i j]
      · intro i; refine Fin.lastCases ?_ ?_ i <;> simp [v', hwe, hv_e]

end StarSubalgebra
