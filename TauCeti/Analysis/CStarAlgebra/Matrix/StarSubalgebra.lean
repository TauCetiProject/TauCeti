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
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.Star.Projection.Add
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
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
/-- If `q` and `p` are star projections with `q * p = q` and `q ≠ p`, then `q.rank < p.rank`. -/
private theorem rank_lt_of_isStarProjection_mul_eq_left {p q : Matrix m m ℂ}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = q) (hne : q ≠ p) :
    q.rank < p.rank := by
  classical
  have hsub : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp hqp
  have hq_sub : q * (p - q) = 0 := by rw [Matrix.mul_sub, hqp, hq.isIdempotentElem.eq, sub_self]
  have hpq : p * q = q := by
    open scoped MatrixOrder in
    exact (hq.le_iff_mul_eq_right hp).mp ((hq.le_iff_mul_eq_left hp).mpr hqp)
  have hsub_q : (p - q) * q = 0 := by rw [Matrix.sub_mul, hpq, hq.isIdempotentElem.eq, sub_self]
  have hrank : p.rank = q.rank + (p - q).rank := by
    simpa only [add_sub_cancel] using
      hq.isIdempotentElem.rank_add hsub.isIdempotentElem hq_sub hsub_q
  have hpos : 0 < (p - q).rank :=
    Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp (sub_ne_zero.mpr hne.symm))
  omega

/-- Every nonzero star projection in `𝒜` dominates a minimal star projection in `𝒜`. -/
theorem exists_minimal_isStarProjection_le (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {p : Matrix m m ℂ} (hp_mem : p ∈ 𝒜) (hp : IsStarProjection p) (hp_ne : p ≠ 0) :
    ∃ f, 𝒜.IsMinimalProj f ∧ f * p = f := by
  let P (q : Matrix m m ℂ) : Prop := q ∈ 𝒜 ∧ IsStarProjection q ∧ q ≠ 0 ∧ q * p = q
  obtain ⟨f, hf, hmin⟩ := exists_minimalFor_of_wellFoundedLT P Matrix.rank
    ⟨p, hp_mem, hp, hp_ne, hp.isIdempotentElem.eq⟩
  refine ⟨f, ⟨hf.1, hf.2.1, hf.2.2.1, fun q hq_mem hq hqf => ?_⟩, hf.2.2.2⟩
  by_contra h
  push Not at h
  have hqP : P q := ⟨hq_mem, hq, h.1, by rw [← hqf, Matrix.mul_assoc, hf.2.2.2]⟩
  have hlt := rank_lt_of_isStarProjection_mul_eq_left hf.2.1 hq hqf h.2
  exact not_le_of_gt hlt (hmin hqP hlt.le)

private theorem append_central_proj_orth {m : Type*} [Fintype m]
    {p q : Matrix m m ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = q)
    {r₁ r₂ : ℕ} {e₁ : Fin r₁ → Matrix m m ℂ} {e₂ : Fin r₂ → Matrix m m ℂ}
    (he₁ : ∀ i, IsStarProjection (e₁ i)) (he₂ : ∀ i, IsStarProjection (e₂ i))
    (ho₁ : ∀ i j, i ≠ j → e₁ i * e₁ j = 0) (ho₂ : ∀ i j, i ≠ j → e₂ i * e₂ j = 0)
    (hle₁ : ∀ i, e₁ i * q = e₁ i) (hle₂ : ∀ i, e₂ i * (p - q) = e₂ i) :
    ∀ i j : Fin (r₁ + r₂), i ≠ j → Fin.append e₁ e₂ i * Fin.append e₁ e₂ j = 0 := by
  classical
  have hsub : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp hqp
  have hq_sub : q * (p - q) = 0 := by rw [Matrix.mul_sub, hqp, hq.isIdempotentElem.eq, sub_self]
  have hpq : p * q = q := by
    open scoped MatrixOrder in
    exact (hq.le_iff_mul_eq_right hp).mp ((hq.le_iff_mul_eq_left hp).mpr hqp)
  have hsub_q : (p - q) * q = 0 := by rw [Matrix.sub_mul, hpq, hq.isIdempotentElem.eq, sub_self]
  intro i j
  refine Fin.addCases (fun i => Fin.addCases (fun j hij => ?_) (fun j _ => ?_) j)
    (fun i => Fin.addCases (fun j _ => ?_) (fun j hij => ?_) j) i
  · simp only [Fin.append_left]; exact ho₁ i j (fun h => hij (by subst h; rfl))
  · simp only [Fin.append_left, Fin.append_right]
    have h2 : (p - q) * e₂ j = e₂ j := by
      open scoped MatrixOrder in
      exact ((he₂ j).le_iff_mul_eq_right hsub).mp (((he₂ j).le_iff_mul_eq_left hsub).mpr (hle₂ j))
    rw [← hle₁ i, ← h2, Matrix.mul_assoc, ← Matrix.mul_assoc q, hq_sub, Matrix.zero_mul,
      Matrix.mul_zero]
  · simp only [Fin.append_right, Fin.append_left]
    have h1 : q * e₁ j = e₁ j := by
      open scoped MatrixOrder in
      exact ((he₁ j).le_iff_mul_eq_right hq).mp (((he₁ j).le_iff_mul_eq_left hq).mpr (hle₁ j))
    rw [← hle₂ i, ← h1, Matrix.mul_assoc, ← Matrix.mul_assoc (p - q), hsub_q, Matrix.zero_mul,
      Matrix.mul_zero]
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
  have : IsClosed (𝒜 : Set (Matrix m m ℂ)) :=
    𝒜.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  set x := f * h * f with hx_def
  have hx_mem : x ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hf.1 hh_mem) hf.1
  have hx_herm : x.IsHermitian := hh.isSelfAdjoint.conjugate_self hf.2.1.isSelfAdjoint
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
    (TauCeti.isStarProjection_cfc_indicator x {μ₀}).mul hf.2.1 hq_comm
  have hqf_eq : q μ₀ * f = f :=
    (hf.2.2.2 _ (𝒜.mul_mem (cfc_mem (𝕜' := ℂ) (s := 𝒜) _ hx_mem) hf.1) hqf_proj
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
  open scoped ComplexStarModule in
  obtain ⟨r₁, hr₁⟩ := exists_smul_eq_of_isMinimalProj_of_isHermitian 𝒜 hf
    (StarMemClass.realPart_mem ha) (ℜ a).property
  open scoped ComplexStarModule in
  obtain ⟨r₂, hr₂⟩ := exists_smul_eq_of_isMinimalProj_of_isHermitian 𝒜 hf
    (StarMemClass.imaginaryPart_mem ha) (ℑ a).property
  refine ⟨r₁ + Complex.I * r₂, ?_⟩
  open scoped ComplexStarModule in
  calc f * a * f = f * ((ℜ a : Matrix m m ℂ) + Complex.I • (ℑ a : Matrix m m ℂ)) * f := by
          rw [realPart_add_I_smul_imaginaryPart]
    _ = f * (ℜ a : Matrix m m ℂ) * f + Complex.I • (f * (ℑ a : Matrix m m ℂ) * f) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = (r₁ + Complex.I * r₂) • f := by rw [hr₁, hr₂, smul_smul, ← add_smul]

omit [DecidableEq m] in
/-- From `xᴴ * x = c • f` with `x ≠ 0` and `f` a nonzero star projection, `c` is a strictly
positive real number. -/
private theorem exists_pos_real_of_conjTranspose_mul_self_eq_smul {x f : Matrix m m ℂ} {c : ℂ}
    (hf : IsStarProjection f) (hf_ne : f ≠ 0) (hx_ne : x ≠ 0) (h : xᴴ * x = c • f) :
    ∃ r : ℝ, 0 < r ∧ c = (r : ℂ) := by
  have hf_tr : f.trace = (f.rank : ℂ) := IsIdempotentElem.trace_eq_rank hf.isIdempotentElem
  have hf_rank_pos : 0 < f.rank := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hf_ne)
  have htr_pos : 0 < (xᴴ * x).trace := by
    rw [Matrix.trace_mul_comm]; exact Matrix.trace_mul_conjTranspose_self_pos hx_ne
  obtain ⟨t, ht_pos, ht_eq⟩ := RCLike.pos_iff_exists_ofReal.mp htr_pos
  have htr_eq : (t : ℂ) = c * (f.rank : ℂ) := by
    have ht_eq' : (t : ℂ) = (xᴴ * x).trace := ht_eq
    rw [ht_eq', h, trace_smul, hf_tr, smul_eq_mul]
  have hrank_neC : (f.rank : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hf_rank_pos.ne'
  refine ⟨t / (f.rank : ℝ), div_pos ht_pos (Nat.cast_pos.2 hf_rank_pos), ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  exact eq_div_of_mul_eq hrank_neC htr_eq.symm

private theorem partialIsometry_sum_proj (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : IsStarProjection f)
    {k : ℕ} (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_e : ∀ i, v i * e = v i) :
    let s := ∑ i, v i * (v i)ᴴ
    s ∈ 𝒜 ∧ IsStarProjection s ∧ s * e = s ∧ (∀ i, v i * f = v i) := by
  intro s
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hv_f (i : Fin k) : v i * f = v i := by
    simpa [star_eq_conjTranspose, hv_orth i i] using (hpi i).mul_star_mul_self_assoc
  have hs_mem : s ∈ 𝒜 := 𝒜.sum_mem fun i _ => 𝒜.mul_mem (hv_mem i) (𝒜.star_mem' (hv_mem i))
  have hs_proj : IsStarProjection s :=
    IsStarProjection.sum_of_mul_eq_zero (fun i _ => (hpi i).isStarProjection_mul_star_self)
      fun i _ j _ hij => ((hpi i).star_mul_eq_zero_iff (hpi j)).mp (by
        simpa [star_eq_conjTranspose, hij] using hv_orth i j)
  have hs_e : s * e = s := by
    simp only [s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, (he.2.2.2.1 (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq,
      ← Matrix.mul_assoc, hv_e i]
  exact ⟨hs_mem, hs_proj, hs_e, hv_f⟩

private theorem partialIsometry_sum_eq_central (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProj e) (hf : 𝒜.IsMinimalProj f)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_e : ∀ i, v i * e = v i)
    (hzero : ∀ a ∈ 𝒜, (e - ∑ i, v i * (v i)ᴴ) * a * f = 0) :
    ∑ i, v i * (v i)ᴴ = e := by
  set s := ∑ i, v i * (v i)ᴴ
  obtain ⟨hs_mem, hs_proj, hs_e, hv_f⟩ := partialIsometry_sum_proj 𝒜 he hf.2.1 v hv_mem hv_orth hv_e
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.2.1 hs_e
  have hse : e * s = s := by
    open scoped MatrixOrder in
    exact (hs_proj.le_iff_mul_eq_right he.2.1).mp ((hs_proj.le_iff_mul_eq_left he.2.1).mpr hs_e)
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
    (_hwf : w * f = w) (_hwe : w * e = w) (hsw : s * (w * wᴴ) = 0)
    (hww_e : w * wᴴ * e = w * wᴴ) :
    (e - (s + w * wᴴ)).rank < (e - s).rank := by
  classical
  have hse : e * s = s := by
    open scoped MatrixOrder in
    exact (hs.le_iff_mul_eq_right he).mp ((hs.le_iff_mul_eq_left he).mpr hs_e)
  have hes_proj : IsStarProjection (e - s) := hs.sub_of_mul_eq_left he hs_e
  have hww_proj : IsStarProjection (w * wᴴ) :=
    (IsStarPartialIsometry.of_star_mul_self_eq hf
      (by simpa [star_eq_conjTranspose] using hww)).isStarProjection_mul_star_self
  have hws : (w * wᴴ) * s = 0 := by
    simpa [conjTranspose_mul, show sᴴ = s from hs.isSelfAdjoint.star_eq] using
      congrArg conjTranspose hsw
  have hnew_proj : IsStarProjection (s + w * wᴴ) := hs.add hww_proj hsw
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
