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
import TauCeti.Algebra.Ring.Idempotent.Basic
import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.Star.Projection.Add
import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Trace.Positive
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Minimal projections and central decompositions of matrix `⋆`-subalgebras

In any `⋆`-subalgebra `𝒜` of a `⋆`-algebra `A`, a nonzero star projection `f ∈ 𝒜` is *minimal*
(`StarSubalgebra.IsMinimalProjection`) when its only star subprojections in `𝒜` are `0` and `f`,
and a nonzero central star projection `e ∈ 𝒜` is *minimal central*
(`StarSubalgebra.IsMinimalCentralProjection`) when its only central star subprojections in `𝒜` are
`0` and `e`.

For a unital `⋆`-subalgebra `𝒜` of the complex matrix algebra `Matrix m m ℂ` over a finite index
type `m`, this file develops the projection decomposition used to factor `𝒜` into simple matrix
blocks without introducing a Wedderburn isomorphism or changing coordinates:

* Every nonzero star projection in `𝒜` dominates a minimal one
  (`StarSubalgebra.exists_isMinimalProjection_mul_eq`), and every corner `f * a * f` with `a ∈ 𝒜`
  is a scalar multiple of `f` (`StarSubalgebra.exists_smul_eq_of_isMinimalProjection`).
* The unit decomposes as a finite sum of pairwise orthogonal minimal central projections
  (`StarSubalgebra.exists_isMinimalCentralProjection_sum_eq_one`).
* For a minimal central projection `e ∈ 𝒜` and a minimal projection `f ∈ 𝒜` with `f * e = f`,
  there is a nonempty finite family of partial isometries `v i ∈ 𝒜` with
  `(v i)ᴴ * v j = δ_{ij} f` and `∑ i, v i * (v i)ᴴ = e`
  (`StarSubalgebra.exists_partialIsometry_of_isMinimalCentralProjection`).
* Corners `(v i)ᴴ * a * v j` between partial isometries with initial projection `f` are scalar
  multiples of `f` (`StarSubalgebra.exists_smul_eq_conjTranspose_mul_mul_of_isMinimalProjection`),
  matrix elements expand in the partial-isometry basis
  (`StarSubalgebra.mul_mul_eq_sum_mul_conjTranspose_mul`,
  `StarSubalgebra.mul_eq_sum_smul_mul_conjTranspose`), and twirling by `v` lands in the commutant
  of `𝒜` (`StarSubalgebra.commute_sum_mul_conjTranspose_mul_of_isMinimalCentralProjection`).

These partial isometries supply the matrix-unit factorization of `𝒜 e` used in the adjacent-
boundary enlargement argument (following Bravyi–Poulin–Terhal) for commuting-projector codes.

## Main definitions

* `StarSubalgebra.IsMinimalProjection`: minimal nonzero star projection in a `⋆`-subalgebra.
* `StarSubalgebra.IsMinimalCentralProjection`: minimal nonzero central star projection in a
  `⋆`-subalgebra.

## Main results

* `StarSubalgebra.exists_isMinimalProjection_mul_eq`
* `StarSubalgebra.exists_isMinimalCentralProjection_sum_eq_one`
* `StarSubalgebra.exists_smul_eq_of_isMinimalProjection`
* `StarSubalgebra.exists_partialIsometry_of_isMinimalCentralProjection`
* `StarSubalgebra.exists_smul_eq_conjTranspose_mul_mul_of_isMinimalProjection`
* `StarSubalgebra.mul_mul_eq_sum_mul_conjTranspose_mul`
* `StarSubalgebra.commute_sum_mul_conjTranspose_mul_of_isMinimalCentralProjection`
* `StarSubalgebra.mul_eq_sum_smul_mul_conjTranspose`

## References

* K. R. Davidson, *C\*-Algebras by Example*, Fields Institute Monographs 6, AMS (1996), §III.1.
* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, proof of Lemma 1.
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace StarSubalgebra

section General

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- A nonzero star projection `f ∈ 𝒜` is **minimal** if its only star subprojections in `𝒜` are
`0` and `f`. -/
structure IsMinimalProjection (𝒜 : StarSubalgebra R A) (f : A) : Prop where
  /-- `f` belongs to `𝒜`. -/
  mem : f ∈ 𝒜
  /-- `f` is a star projection. -/
  isStarProjection : IsStarProjection f
  /-- `f` is nonzero. -/
  ne_zero : f ≠ 0
  /-- Every star subprojection of `f` in `𝒜` is `0` or `f`. -/
  eq_zero_or_eq : ∀ q ∈ 𝒜, IsStarProjection q → q * f = q → q = 0 ∨ q = f

/-- A nonzero central star projection `e ∈ 𝒜` is **minimal central** if its only central star
subprojections in `𝒜` are `0` and `e`. -/
structure IsMinimalCentralProjection (𝒜 : StarSubalgebra R A) (e : A) : Prop where
  /-- `e` belongs to `𝒜`. -/
  mem : e ∈ 𝒜
  /-- `e` is a star projection. -/
  isStarProjection : IsStarProjection e
  /-- `e` is nonzero. -/
  ne_zero : e ≠ 0
  /-- `e` commutes with every element of `𝒜`. -/
  commute : ∀ a ∈ 𝒜, Commute e a
  /-- Every central star subprojection of `e` in `𝒜` is `0` or `e`. -/
  eq_zero_or_eq :
    ∀ q ∈ 𝒜, IsStarProjection q → (∀ a ∈ 𝒜, Commute q a) → q * e = q → q = 0 ∨ q = e

end General

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Every nonzero star projection in `𝒜` dominates a minimal star projection in `𝒜`. -/
theorem exists_isMinimalProjection_mul_eq (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {p : Matrix m m ℂ} (hp_mem : p ∈ 𝒜) (hp : IsStarProjection p) (hp_ne : p ≠ 0) :
    ∃ f, 𝒜.IsMinimalProjection f ∧ f * p = f := by
  let P (q : Matrix m m ℂ) : Prop := q ∈ 𝒜 ∧ IsStarProjection q ∧ q ≠ 0 ∧ q * p = q
  obtain ⟨f, hf, hmin⟩ := exists_minimalFor_of_wellFoundedLT P Matrix.rank
    ⟨p, hp_mem, hp, hp_ne, hp.isIdempotentElem.eq⟩
  refine ⟨f, ⟨hf.1, hf.2.1, hf.2.2.1, fun q hq_mem hq hqf => ?_⟩, hf.2.2.2⟩
  by_contra h
  push Not at h
  have hqP : P q := ⟨hq_mem, hq, h.1, by rw [← hqf, Matrix.mul_assoc, hf.2.2.2]⟩
  have hlt := hq.rank_lt_of_mul_eq_left hf.2.1 hqf h.2
  exact not_le_of_gt hlt (hmin hqP hlt.le)

private theorem append_central_proj_orth {m : Type*} [Fintype m]
    {p q : Matrix m m ℂ} (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = q)
    {r₁ r₂ : ℕ} {e₁ : Fin r₁ → Matrix m m ℂ} {e₂ : Fin r₂ → Matrix m m ℂ}
    (he₁ : ∀ i, IsStarProjection (e₁ i)) (he₂ : ∀ i, IsStarProjection (e₂ i))
    (ho₁ : ∀ i j, i ≠ j → e₁ i * e₁ j = 0) (ho₂ : ∀ i j, i ≠ j → e₂ i * e₂ j = 0)
    (hle₁ : ∀ i, e₁ i * q = e₁ i) (hle₂ : ∀ i, e₂ i * (p - q) = e₂ i) :
    ∀ i j : Fin (r₁ + r₂), i ≠ j → Fin.append e₁ e₂ i * Fin.append e₁ e₂ j = 0 := by
  have hsub : IsStarProjection (p - q) := hq.sub_of_mul_eq_left hp hqp
  have hq_sub : q * (p - q) = 0 := hq.isIdempotentElem.mul_sub_eq_zero_of_mul_eq_self hqp
  have hpq : p * q = q := hq.isSelfAdjoint.mul_eq_right_of_mul_eq_left hp.isSelfAdjoint hqp
  have hsub_q : (p - q) * q = 0 := hq.isIdempotentElem.sub_mul_eq_zero_of_mul_eq_self hpq
  intro i j
  refine Fin.addCases (fun i => Fin.addCases (fun j hij => ?_) (fun j _ => ?_) j)
    (fun i => Fin.addCases (fun j _ => ?_) (fun j hij => ?_) j) i
  · simp only [Fin.append_left]; exact ho₁ i j (fun h => hij (by subst h; rfl))
  · simp only [Fin.append_left, Fin.append_right]
    have h2 : (p - q) * e₂ j = e₂ j :=
      (he₂ j).isSelfAdjoint.mul_eq_right_of_mul_eq_left hsub.isSelfAdjoint (hle₂ j)
    rw [← hle₁ i, ← h2, Matrix.mul_assoc, ← Matrix.mul_assoc q, hq_sub, Matrix.zero_mul,
      Matrix.mul_zero]
  · simp only [Fin.append_right, Fin.append_left]
    have h1 : q * e₁ j = e₁ j :=
      (he₁ j).isSelfAdjoint.mul_eq_right_of_mul_eq_left hq.isSelfAdjoint (hle₁ j)
    rw [← hle₂ i, ← h1, Matrix.mul_assoc, ← Matrix.mul_assoc (p - q), hsub_q, Matrix.zero_mul,
      Matrix.mul_zero]
  · simp only [Fin.append_right]; exact ho₂ i j (fun h => hij (by subst h; rfl))

private theorem exists_isMinimalCentralProjection_sum_eq (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) :
    ∀ n, ∀ p : Matrix m m ℂ, p.rank = n → p ∈ 𝒜 → IsStarProjection p →
      (∀ a ∈ 𝒜, Commute p a) →
      ∃ (r : ℕ) (e : Fin r → Matrix m m ℂ),
        (∀ i, 𝒜.IsMinimalCentralProjection (e i)) ∧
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
      have hq_lt : q.rank < n := hr ▸ hq.rank_lt_of_mul_eq_left hp hqp hq_nep
      have hsub_lt : (p - q).rank < n := hr ▸ hsub.rank_lt_of_mul_eq_left hp
        hsub_mul (fun h => hq_ne0 (by simpa using congrArg (p - ·) h))
      obtain ⟨r₁, e₁, he₁, ho₁, hle₁, hs₁⟩ := ih q.rank hq_lt q rfl hq_mem hq hq_cent
      obtain ⟨r₂, e₂, he₂, ho₂, hle₂, hs₂⟩ :=
        ih (p - q).rank hsub_lt (p - q) rfl (𝒜.sub_mem hp_mem hq_mem) hsub
          (fun a ha => (hp_cent a ha).sub_left (hq_cent a ha))
      refine ⟨r₁ + r₂, Fin.append e₁ e₂, ?_,
        append_central_proj_orth hp hq hqp (fun i => (he₁ i).isStarProjection)
          (fun i => (he₂ i).isStarProjection) ho₁ ho₂ hle₁ hle₂, ?_,
        by simp [Fin.sum_univ_add, hs₁, hs₂]⟩
      · intro i; refine Fin.addCases (fun i => by simpa using he₁ i)
          (fun j => by simpa using he₂ j) i
      · intro i; refine Fin.addCases
          (fun i => by simp only [Fin.append_left]; rw [← hle₁ i, Matrix.mul_assoc, hqp])
          (fun j => by simp only [Fin.append_right]; rw [← hle₂ j, Matrix.mul_assoc, hsub_mul]) i

/-- The identity of a matrix `⋆`-subalgebra decomposes as a finite sum of pairwise orthogonal
minimal central star projections. -/
theorem exists_isMinimalCentralProjection_sum_eq_one (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) :
    ∃ (r : ℕ) (e : Fin r → Matrix m m ℂ),
      (∀ i, 𝒜.IsMinimalCentralProjection (e i)) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      ∑ i, e i = 1 := by
  obtain ⟨r, e, he, ho, _, hs⟩ :=
    exists_isMinimalCentralProjection_sum_eq 𝒜 (1 : Matrix m m ℂ).rank 1 rfl 𝒜.one_mem
      (IsStarProjection.one _) (fun a _ => Commute.one_left a)
  exact ⟨r, e, he, ho, hs⟩

private theorem exists_smul_eq_of_isMinimalProjection_of_isHermitian
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {f h : Matrix m m ℂ} (hf : 𝒜.IsMinimalProjection f)
    (hh_mem : h ∈ 𝒜) (hh : h.IsHermitian) :
    ∃ r : ℝ, f * h * f = (r : ℂ) • f := by
  classical
  have : IsClosed (𝒜 : Set (Matrix m m ℂ)) :=
    𝒜.toSubalgebra.toSubmodule.isClosed_of_finiteDimensional
  set x := f * h * f with hx_def
  have hx_mem : x ∈ 𝒜 := 𝒜.mul_mem (𝒜.mul_mem hf.mem hh_mem) hf.mem
  have hx_herm : x.IsHermitian := hh.isSelfAdjoint.conjugate_self hf.isStarProjection.isSelfAdjoint
  have hcomm_f : Commute f x := by
    rw [Commute, SemiconjBy, hx_def]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc f f, hf.isStarProjection.isIdempotentElem.eq]
  set s := Finset.univ.image hx_herm.eigenvalues
  set q : ℝ → Matrix m m ℂ := fun μ => cfc (Set.indicator {μ} (1 : ℝ → ℝ)) x
  have hsum_f : ∑ μ ∈ s, q μ * f = f := by
    rw [← Finset.sum_mul, show ∑ μ ∈ s, q μ = 1 from by
      simpa [s, q] using (hx_herm.sum_smul_cfc_indicator_eq_cfc (fun _ => 1)).trans
        (cfc_const_one ℝ x), Matrix.one_mul]
  obtain ⟨μ₀, -, hμ₀_ne⟩ : ∃ μ ∈ s, q μ * f ≠ 0 := by
    by_contra hall; push Not at hall
    exact hf.ne_zero (by rw [← hsum_f, Finset.sum_eq_zero hall])
  have hq_comm : Commute (q μ₀) f := (Commute.cfc_real hcomm_f.symm _).symm |> Commute.symm
  have hqf_proj : IsStarProjection (q μ₀ * f) :=
    (TauCeti.isStarProjection_cfc_indicator x {μ₀}).mul hf.isStarProjection hq_comm
  have hqf_eq : q μ₀ * f = f :=
    (hf.eq_zero_or_eq _ (𝒜.mul_mem (cfc_mem (𝕜' := ℂ) (s := 𝒜) _ hx_mem) hf.mem) hqf_proj
      (by rw [Matrix.mul_assoc, hf.isStarProjection.isIdempotentElem.eq])).resolve_left hμ₀_ne
  refine ⟨μ₀, ?_⟩
  calc x = x * (q μ₀ * f) := by
          rw [hqf_eq]; simp only [hx_def, Matrix.mul_assoc, hf.isStarProjection.isIdempotentElem.eq]
    _ = (x * q μ₀) * f := (Matrix.mul_assoc _ _ _).symm
    _ = (μ₀ : ℂ) • f := by
          rw [hx_herm.mul_cfc_indicator_eq_smul μ₀, smul_mul_assoc, hqf_eq]; ext i j; simp

/-- Every corner `f * a * f` of `𝒜` at a minimal star projection `f ∈ 𝒜` is a scalar multiple
of `f`. -/
theorem exists_smul_eq_of_isMinimalProjection (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {f a : Matrix m m ℂ} (hf : 𝒜.IsMinimalProjection f) (ha : a ∈ 𝒜) :
    ∃ c : ℂ, f * a * f = c • f := by
  open scoped ComplexStarModule in
  obtain ⟨r₁, hr₁⟩ := exists_smul_eq_of_isMinimalProjection_of_isHermitian 𝒜 hf
    (StarMemClass.realPart_mem ha) (ℜ a).property
  open scoped ComplexStarModule in
  obtain ⟨r₂, hr₂⟩ := exists_smul_eq_of_isMinimalProjection_of_isHermitian 𝒜 hf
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
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProjection e) (hf : IsStarProjection f)
    {k : ℕ} (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_e : ∀ i, v i * e = v i) :
    let s := ∑ i, v i * (v i)ᴴ
    s ∈ 𝒜 ∧ IsStarProjection s ∧ s * e = s ∧ (∀ i, v i * f = v i) := by
  intro s
  have hpi (i : Fin k) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq hf (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hv_f (i : Fin k) : v i * f = v i :=
    hf.mul_right_of_star_mul_self_eq (by simpa [star_eq_conjTranspose] using hv_orth i i)
  have hs_mem : s ∈ 𝒜 := 𝒜.sum_mem fun i _ => 𝒜.mul_mem (hv_mem i) (𝒜.star_mem' (hv_mem i))
  have hs_proj : IsStarProjection s :=
    IsStarProjection.sum_of_mul_eq_zero (fun i _ => (hpi i).isStarProjection_mul_star_self)
      fun i _ j _ hij => ((hpi i).star_mul_eq_zero_iff (hpi j)).mp (by
        simpa [star_eq_conjTranspose, hij] using hv_orth i j)
  have hs_e : s * e = s := by
    simp only [s, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, (he.commute (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq,
      ← Matrix.mul_assoc, hv_e i]
  exact ⟨hs_mem, hs_proj, hs_e, hv_f⟩

private theorem partialIsometry_sum_eq_central (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f)
    {k : ℕ} (hk : 0 < k) (v : Fin k → Matrix m m ℂ) (hv_mem : ∀ i, v i ∈ 𝒜)
    (hv_orth : ∀ i j, (v i)ᴴ * v j = if i = j then f else 0) (hv_e : ∀ i, v i * e = v i)
    (hzero : ∀ a ∈ 𝒜, (e - ∑ i, v i * (v i)ᴴ) * a * f = 0) :
    ∑ i, v i * (v i)ᴴ = e := by
  set s := ∑ i, v i * (v i)ᴴ
  obtain ⟨hs_mem, hs_proj, hs_e, hv_f⟩ :=
    partialIsometry_sum_proj 𝒜 he hf.isStarProjection v hv_mem hv_orth hv_e
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.isStarProjection hs_e
  have hse : e * s = s :=
    hs_proj.isSelfAdjoint.mul_eq_right_of_mul_eq_left he.isStarProjection.isSelfAdjoint hs_e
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
      rwa [Matrix.mul_assoc, ← (he.commute a ha).eq, ← Matrix.mul_assoc, hs_e] at this
    have hr : a * s = s * a * s := by
      have : e * a * s = s * a * s := sub_eq_zero.1 (by simpa [Matrix.sub_mul] using h1)
      rwa [(he.commute a ha).eq, Matrix.mul_assoc, hse] at this
    exact hl.trans hr.symm
  have hs_ne : s ≠ 0 := fun hs0 => by
    have : (v ⟨0, hk⟩)ᴴ * s * v ⟨0, hk⟩ = f := by
      simp [s, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc, hv_orth, hv_f]
    rw [hs0, Matrix.mul_zero, Matrix.zero_mul] at this
    exact hf.ne_zero this.symm
  exact (he.eq_zero_or_eq s hs_mem hs_proj hs_cent hs_e).resolve_left hs_ne

omit [DecidableEq m] in
/-- Adding a partial isometry `w` with `wᴴ * w = f ≠ 0` orthogonal to `s` strictly decreases
the rank of `e - s`. -/
private theorem partialIsometry_rank_lt_step {e f s w : Matrix m m ℂ}
    (he : IsStarProjection e) (hf : IsStarProjection f) (hf_ne : f ≠ 0)
    (hs : IsStarProjection s) (hs_e : s * e = s) (hww : wᴴ * w = f)
    (hsw : s * (w * wᴴ) = 0) (hww_e : w * wᴴ * e = w * wᴴ) :
    (e - (s + w * wᴴ)).rank < (e - s).rank := by
  have hse : e * s = s := hs.isSelfAdjoint.mul_eq_right_of_mul_eq_left he.isSelfAdjoint hs_e
  have hes_proj : IsStarProjection (e - s) := hs.sub_of_mul_eq_left he hs_e
  have hww_proj : IsStarProjection (w * wᴴ) :=
    (IsStarPartialIsometry.of_star_mul_self_eq hf
      (by simpa [star_eq_conjTranspose] using hww)).isStarProjection_mul_star_self
  have hws : (w * wᴴ) * s = 0 := by
    simpa [hww_proj.isSelfAdjoint.star_eq] using
      hs.isSelfAdjoint.star_mul_eq_zero_of_mul_eq_zero hsw
  have hnew_proj : IsStarProjection (s + w * wᴴ) := hs.add hww_proj hsw
  have hmul : (e - (s + w * wᴴ)) * (e - s) = e - (s + w * wᴴ) := by
    calc (e - (s + w * wᴴ)) * (e - s)
        = e * e - e * s - (s * e + w * wᴴ * e) + (s * s + w * wᴴ * s) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul]; abel
      _ = e - (s + w * wᴴ) := by
            rw [he.isIdempotentElem.eq, hse, hs_e, hww_e, hs.isIdempotentElem.eq, hws]; abel
  refine (hnew_proj.sub_of_mul_eq_left he
    (by rw [Matrix.add_mul, hs_e, hww_e])).rank_lt_of_mul_eq_left hes_proj hmul fun heq => ?_
  have hww0 : w * wᴴ = 0 := by
    simpa [sub_self, sub_add_eq_sub_sub, sub_sub_cancel] using congrArg (fun M => e - s - M) heq
  refine hf_ne ?_
  have : wᴴ * (w * wᴴ) * w = f := by
    rw [← Matrix.mul_assoc, hww, Matrix.mul_assoc, hww, hf.isIdempotentElem.eq]
  rw [hww0, Matrix.mul_zero, Matrix.zero_mul] at this; exact this.symm

/-- For a nonempty family `v` in `𝒜` with `(v i)ᴴ * v j = δ_{ij} f` and `v i * e = v i`, either
`s = ∑ i, v i * (v i)ᴴ` equals `e`, or there is a further partial isometry `w ∈ 𝒜` with
`wᴴ * w = f`, orthogonal to all `v i`, such that `e - (s + w * wᴴ)` has smaller rank than
`e - s`. -/
private theorem partialIsometry_step (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ))
    {e f : Matrix m m ℂ} (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f)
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
  obtain ⟨hs_mem, hs_proj, hs_e, -⟩ :=
    partialIsometry_sum_proj 𝒜 he hf.isStarProjection v hv_mem hv_orth hv_e
  have hes_proj : IsStarProjection (e - s) := hs_proj.sub_of_mul_eq_left he.isStarProjection hs_e
  obtain ⟨a, ha, hx_ne⟩ := hzero
  set x := (e - s) * a * f
  have hxx : xᴴ * x = f * (aᴴ * (e - s) * a) * f := by
    simp only [x, conjTranspose_mul, show fᴴ = f from hf.isStarProjection.isSelfAdjoint.star_eq,
      show (e - s)ᴴ = e - s from hes_proj.isSelfAdjoint.star_eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (e - s) (e - s), hes_proj.isIdempotentElem.eq]
  obtain ⟨c, hc⟩ := 𝒜.exists_smul_eq_of_isMinimalProjection hf
    (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' ha) (𝒜.sub_mem he.mem hs_mem)) ha)
  obtain ⟨r, hr_pos, rfl⟩ := exists_pos_real_of_conjTranspose_mul_self_eq_smul
    hf.isStarProjection hf.ne_zero hx_ne (hxx.trans hc)
  set w : Matrix m m ℂ := ((Real.sqrt r : ℂ)⁻¹) • x
  have hw_mem : w ∈ 𝒜 := 𝒜.smul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.sub_mem he.mem hs_mem) ha) hf.mem) _
  have hww : wᴴ * w = f := by
    have hsq : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = r := by
      exact_mod_cast Real.mul_self_sqrt hr_pos.le
    have hr0 : (Real.sqrt r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr_pos).ne'
    have hsc : (Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹ * r = 1 := by rw [← hsq]; field_simp
    calc wᴴ * w = ((Real.sqrt r : ℂ)⁻¹ * (Real.sqrt r : ℂ)⁻¹) • (xᴴ * x) := by
          simp [w, conjTranspose_smul, smul_smul]
      _ = f := by rw [hxx.trans hc, smul_smul, hsc, one_smul]
  have hvw (i : Fin k) : (v i)ᴴ * w = 0 := by
    have hev : e * (v i)ᴴ = (v i)ᴴ := by
      simpa [conjTranspose_mul, ← star_eq_conjTranspose, he.isStarProjection.isSelfAdjoint.star_eq]
        using congrArg conjTranspose (hv_e i)
    have hfv : f * (v i)ᴴ = (v i)ᴴ :=
      hf.isStarProjection.mul_star_of_star_mul_self_eq
        (by simpa [star_eq_conjTranspose] using hv_orth i i)
    have hves : (v i)ᴴ * (e - s) = 0 := by
      rw [Matrix.mul_sub, (he.commute (v i)ᴴ (𝒜.star_mem' (hv_mem i))).symm.eq, hev]
      simp [s, Finset.mul_sum, ← Matrix.mul_assoc, hv_orth, hfv]
    simp only [w, Matrix.mul_smul, x, ← Matrix.mul_assoc, hves, Matrix.zero_mul, smul_zero]
  have hwe : w * e = w := by simp [w, x, Matrix.mul_assoc, hfe]
  have hww_e : w * wᴴ * e = w * wᴴ := by
    rw [Matrix.mul_assoc, (he.commute wᴴ (𝒜.star_mem' hw_mem)).symm.eq, ← Matrix.mul_assoc, hwe]
  exact ⟨w, hw_mem, hww, hwe, hvw,
    fun i => by simpa [conjTranspose_mul] using congrArg conjTranspose (hvw i),
    partialIsometry_rank_lt_step he.isStarProjection hf.isStarProjection hf.ne_zero hs_proj hs_e
      hww (by simp [s, Finset.sum_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (v _)ᴴ w, hvw]) hww_e⟩

/-- For a minimal central projection `e ∈ 𝒜` and a minimal projection `f ∈ 𝒜` with `f * e = f`,
there is a nonempty finite family of partial isometries `v : Fin k → Matrix m m ℂ` in `𝒜` such
that `(v i)ᴴ * v j = δ_{ij} f` and `∑ i, v i * (v i)ᴴ = e`. -/
theorem exists_partialIsometry_of_isMinimalCentralProjection
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {e f : Matrix m m ℂ}
    (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f) (hfe : f * e = f) :
    ∃ (k : ℕ) (v : Fin k → Matrix m m ℂ), 0 < k ∧
      (∀ i, v i ∈ 𝒜) ∧
      (∀ i j, (v i)ᴴ * v j = if i = j then f else 0) ∧
      ∑ i, v i * (v i)ᴴ = e := by
  suffices h : ∀ n, ∀ (k : ℕ) (v : Fin k → Matrix m m ℂ),
      (e - ∑ i, v i * (v i)ᴴ).rank = n → 0 < k → (∀ i, v i ∈ 𝒜) →
      (∀ i j, (v i)ᴴ * v j = if i = j then f else 0) → (∀ i, v i * e = v i) →
      ∃ (k' : ℕ) (v' : Fin k' → Matrix m m ℂ), 0 < k' ∧ (∀ i, v' i ∈ 𝒜) ∧
        (∀ i j, (v' i)ᴴ * v' j = if i = j then f else 0) ∧ ∑ i, v' i * (v' i)ᴴ = e by
    have h0_orth : ∀ i j : Fin 1, fᴴ * f = if i = j then f else 0 := fun i j => by
      simp [show fᴴ = f from hf.isStarProjection.isSelfAdjoint.star_eq,
        hf.isStarProjection.isIdempotentElem.eq, Subsingleton.elim i j]
    exact h (e - ∑ _ : Fin 1, f * fᴴ).rank 1 (fun _ => f) rfl Nat.one_pos
      (fun _ => hf.mem) h0_orth (fun _ => hfe)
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

/-- Every corner `uᴴ * a * w` of `𝒜` between partial isometries with initial projection a minimal
projection `f ∈ 𝒜` is a scalar multiple of `f`. -/
theorem exists_smul_eq_conjTranspose_mul_mul_of_isMinimalProjection
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {f u w a : Matrix m m ℂ}
    (hf : 𝒜.IsMinimalProjection f) (hu : u ∈ 𝒜) (hw : w ∈ 𝒜)
    (huu : uᴴ * u = f) (hww : wᴴ * w = f) (ha : a ∈ 𝒜) :
    ∃ c : ℂ, uᴴ * a * w = c • f := by
  have hwf : w * f = w :=
    hf.isStarProjection.mul_right_of_star_mul_self_eq (by simpa [star_eq_conjTranspose] using hww)
  have hfud : f * uᴴ = uᴴ :=
    hf.isStarProjection.mul_star_of_star_mul_self_eq (by simpa [star_eq_conjTranspose] using huu)
  obtain ⟨c, hc⟩ := 𝒜.exists_smul_eq_of_isMinimalProjection hf
    (𝒜.mul_mem (𝒜.mul_mem (𝒜.star_mem' hu) ha) hw)
  refine ⟨c, ?_⟩
  rw [← hc,
    show f * (star u * a * w) = star u * a * w by
      simpa only [← Matrix.mul_assoc, star_eq_conjTranspose] using congrArg (· * a * w) hfud,
    show (star u * a * w) * f = star u * a * w by simp only [Matrix.mul_assoc, hwf],
    star_eq_conjTranspose]

omit [DecidableEq m] in
/-- Two-sided expansion of `e * M * e` from a decomposition `∑ i, v i * (v i)ᴴ = e`. -/
theorem mul_mul_eq_sum_mul_conjTranspose_mul {κ : Type*} [Fintype κ]
    {e : Matrix m m ℂ} {v : κ → Matrix m m ℂ} (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (M : Matrix m m ℂ) :
    e * M * e = ∑ i, ∑ j, v i * ((v i)ᴴ * M * v j) * (v j)ᴴ := by
  conv_lhs => rw [← hv_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.mul_assoc]
  exact Finset.sum_comm

/-- Twirling a matrix `M` by partial isometries spanning a minimal central projection `e ∈ 𝒜`
produces an element commuting with every `a ∈ 𝒜`. -/
theorem commute_sum_mul_conjTranspose_mul_of_isMinimalCentralProjection {κ : Type*} [Fintype κ]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {e f : Matrix m m ℂ}
    (he : 𝒜.IsMinimalCentralProjection e) (hf : 𝒜.IsMinimalProjection f) (hfe : f * e = f)
    {v : κ → Matrix m m ℂ} (hv_mem : ∀ i, v i ∈ 𝒜) (hv_orth : ∀ i, (v i)ᴴ * v i = f)
    (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    (M : Matrix m m ℂ) {i j : κ} {a : Matrix m m ℂ} (ha : a ∈ 𝒜) :
    Commute a (∑ l : κ, v l * ((v i)ᴴ * M * v j) * (v l)ᴴ) := by
  let X := (v i)ᴴ * M * v j
  let T := ∑ l : κ, v l * X * (v l)ᴴ
  have hpi (l : κ) : IsStarPartialIsometry (v l) :=
    .of_star_mul_self_eq hf.isStarProjection (by simpa [star_eq_conjTranspose] using hv_orth l)
  have hvf (l : κ) : v l * f = v l :=
    hf.isStarProjection.mul_right_of_star_mul_self_eq
      (by simpa [star_eq_conjTranspose] using hv_orth l)
  have hve (l : κ) : v l * e = v l := (hpi l).mul_eq_self_of_star_mul_self_mul_eq
    (by simpa [star_eq_conjTranspose, hv_orth l] using hfe)
  have hev (l : κ) : e * v l = v l := by rw [(he.commute _ (hv_mem l)).eq, hve l]
  have hvde (l : κ) : (v l)ᴴ * e = (v l)ᴴ := by
    rw [← star_eq_conjTranspose, ← (he.commute _ (𝒜.star_mem' (hv_mem l))).eq]
    simpa [star_mul, he.isStarProjection.isSelfAdjoint.star_eq] using congrArg star (hve l)
  have heT : e * T = T := by
    simp only [T, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [← mul_assoc, hev l]
  have hTe : T * e = T := by
    simp only [T, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by simp only [mul_assoc, hvde l]
  rw [Commute, SemiconjBy]
  calc a * T = (a * e) * T := by rw [mul_assoc, heT]
    _ = e * a * T := by rw [(he.commute a ha).symm.eq]
    _ = ∑ p, ∑ q, v p * ((v p)ᴴ * a * v q) * X * (v q)ᴴ := by
          rw [← hv_sum]; simp only [T, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = ∑ p, ∑ q, v p * X * ((v p)ᴴ * a * v q) * (v q)ᴴ :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
            obtain ⟨c, hfix⟩ := 𝒜.exists_smul_eq_conjTranspose_mul_mul_of_isMinimalProjection
              hf (hv_mem p) (hv_mem q) (hv_orth p) (hv_orth q) ha
            rw [hfix, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              hvf p, mul_assoc (v p) X f, show X * f = X by simp only [X, mul_assoc, hvf j],
              Matrix.smul_mul]
    _ = T * (a * e) := by
          rw [← hv_sum]; simp only [T, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
    _ = T * a := by rw [(he.commute a ha).symm.eq, ← Matrix.mul_assoc, hTe]

/-- Expanding `e * M` in a partial-isometry basis of the central block `e 𝒜`. -/
theorem mul_eq_sum_smul_mul_conjTranspose {κ : Type*} [Fintype κ]
    (𝒜 : StarSubalgebra ℂ (Matrix m m ℂ)) {e f : Matrix m m ℂ}
    (he : 𝒜.IsMinimalCentralProjection e) (hf : IsStarProjection f)
    {v : κ → Matrix m m ℂ} (hv_orth : ∀ i, (v i)ᴴ * v i = f) (hv_sum : ∑ i, v i * (v i)ᴴ = e)
    {M : Matrix m m ℂ} (hM : M ∈ 𝒜) {c : κ → κ → ℂ} (hc : ∀ i j, (v i)ᴴ * M * v j = c i j • f) :
    e * M = ∑ i, ∑ j, c i j • (v i * (v j)ᴴ) := by
  calc e * M = e * M * e := by
          rw [(he.commute _ hM).eq, mul_assoc, he.isStarProjection.isIdempotentElem.eq,
            ← (he.commute _ hM).eq]
    _ = ∑ i, ∑ j, v i * ((v i)ᴴ * M * v j) * (v j)ᴴ :=
          mul_mul_eq_sum_mul_conjTranspose_mul hv_sum M
    _ = ∑ i, ∑ j, c i j • (v i * (v j)ᴴ) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            rw [hc i j, Matrix.mul_smul, Matrix.smul_mul,
              hf.mul_right_of_star_mul_self_eq (by simpa [star_eq_conjTranspose] using hv_orth i)]

end StarSubalgebra
