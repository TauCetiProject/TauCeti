/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Eigenvalue.DoubleOrder
import TauCeti.Analysis.InnerProductSpace.Variational.MinMax
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumericalAnalysis.Eigenvalue.RitzValueConvergence

/-!
# The error of Galerkin eigenvectors

Let `P` be a real compact form pair with inclusion `j : V → H` and form `a`, and let `S` be the
solution map of `P` on a trial subspace `L` of `V`. A variational eigenvector `e` of eigenvalue `λ`,
`a(e, v) = λ ⟪j e, j v⟫` for every `v`, has the Galerkin approximation `x = S (λ j e)`, which need
not itself be a discrete eigenvector. This file bounds the distance from `e` to the span of the
discrete eigenvectors of `L` whose eigenvalues are near `λ`, by the error `e - x` of that
approximation and hence by the distance from the eigenspace of `λ` to `L`.

Let `wⱼ ∈ L` be discrete eigenvectors, `a(wⱼ, v) = μⱼ ⟪j wⱼ, j v⟫` for `v ∈ L`, with orthonormal
images `j wⱼ`, spanning `L`. Testing the equation of `x` with `wⱼ` gives, for the coefficients
`cⱼ` of `x = ∑ cⱼ wⱼ`,

`(μⱼ - λ) cⱼ = λ ⟪j wⱼ, j (e - x)⟫`.

If `|μⱼ - λ| ≥ g > 0` for `j` outside a set `s` of indices, then Bessel's inequality bounds the part
of `x` outside `span {wⱼ | j ∈ s}` by `‖j (e - x)‖`, both in `H` and in the energy. A shifted
coercivity bound `α ‖u‖² ≤ a(u, u) + ω ‖j u‖²` on `L`, with `α > 0` and `ω ≥ 0`, which every compact
form pair has, turns these into a bound in the norm of `V`
(`TauCeti.CompactFormPair.exists_mem_span_norm_sub_le_of_le_abs_sub`). No complexification, spectral
projection or convergence of eigenspaces is involved, and the constants are explicit in `α` and
`ω`. Completeness of `V` and `H` is not needed.

For a family of trial spaces, let `V` and `H` be complete, and let `S₀` be a solution map on `V`.
For finite-dimensional trial spaces `Lᵢ` whose solution operators converge in norm to `j ∘ S₀`, the
Ritz values `rayleighMinMax Lᵢ j`, `j < dim Lᵢ`, whose limit `rayleighMinMax ⊤ j` differs from `λ`
stay away from `λ` uniformly in `j`
(`TauCeti.CompactFormPair.exists_pos_eventually_le_abs_rayleighMinMax_sub`). So `s` can be taken to
be the indices `j` with `rayleighMinMax ⊤ j = λ`, the positions of `λ` in the ordered list of
eigenvalues counted with multiplicity.

## Main results

The last two results assume `V` and `H` complete. Only the last one assumes `a` coercive, for Céa's
lemma.

* `TauCeti.CompactFormPair.exists_mem_span_norm_sub_le_of_le_abs_sub`: the bound on a fixed trial
  space, in the norms of `H` and of `V`, with explicit constants.
* `TauCeti.CompactFormPair.exists_eventually_exists_mem_span_norm_sub_le`: along a norm convergent
  family of trial spaces, one combination `v` of the discrete eigenvectors at the positions of `λ`
  has `‖j (e - v)‖ ≤ C ‖j (e - S (λ j e))‖` and `‖e - v‖ ≤ C ‖e - S (λ j e)‖`. The bound in `H`
  retains the higher order that a duality argument gives for the Galerkin error in `H`.
* `TauCeti.CompactFormPair.exists_mem_span_norm_sub_le`: `‖e - v‖ ≤ C δ(E, L) ‖e‖` for every `e` in
  the eigenspace `E` of `λ`, with `δ(E, L)` the directed gap in `V`.

## References

* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  1–120, Theorem 9.13, p. 64, and Corollary 9.4, p. 62 (derived there from the Babuška–Osborn
  theory of spectral projections).
* G. Strang and G. J. Fix, *An Analysis of the Finite Element Method*, Prentice-Hall, 1973,
  Chapter 6, for the expansion of the Galerkin approximation in discrete eigenvectors.
-/

public section

open Filter Metric Module Topology Submodule
open scoped InnerProductSpace

namespace TauCeti

namespace CompactFormPair

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {P : CompactFormPair ℝ V H}

/-! ### The error at a fixed trial space -/

section Fixed

variable {κ : Type*} {L : Submodule ℝ V} {w : κ → V} {μ : κ → ℝ}

/-- On a combination of discrete eigenvectors with orthonormal images the energy is diagonal:
`q(∑ cⱼ wⱼ) = ∑ μⱼ cⱼ²`. -/
private theorem energy_sum_smul_eq (hwL : ∀ j, w j ∈ L)
    (hw : Orthonormal ℝ fun j ↦ P.inclusion (w j))
    (heq : ∀ j, ∀ v ∈ L, P.form (w j) v = μ j * ⟪P.inclusion (w j), P.inclusion v⟫_ℝ)
    (t : Finset κ) (c : κ → ℝ) :
    P.energy (∑ j ∈ t, c j • w j) = ∑ j ∈ t, μ j * c j ^ 2 := by
  -- The eigen-equation holds on `L` only, so restrict the form and the inclusion to `L`.
  have h := apply_sum_smul_sum_smul_eq_sum_mul_sq (B := P.form.toLinearMap₁₂.domRestrict₁₂ L L)
    (J := (P.inclusion : V →ₗ[ℝ] H) ∘ₗ L.subtype) (u := fun j ↦ ⟨w j, hwL j⟩) hw (fun _ ↦ rfl)
    (fun j v ↦ heq j v v.property) c t
  rw [LinearMap.domRestrict₁₂_apply] at h
  simpa only [energy_def, RCLike.re_to_real, coe_sum, coe_smul,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply] using h

/-- The two real inequalities behind the bound on one coefficient outside the cluster: from
`(m - λ) c = λ t` and `|m - λ| ≥ g > 0`. -/
private theorem sq_le_and_mul_sq_le {m lam g c t : ℝ} (hg : 0 < g) (hgap : g ≤ |m - lam|)
    (h : (m - lam) * c = lam * t) :
    c ^ 2 ≤ (|lam| / g) ^ 2 * t ^ 2 ∧
      m * c ^ 2 ≤ (1 / g + |lam| / g ^ 2) * lam ^ 2 * t ^ 2 := by
  have hsq : |m - lam| ^ 2 * c ^ 2 = lam ^ 2 * t ^ 2 := by
    rw [sq_abs, ← mul_pow, h, mul_pow]
  have h1 : g * (|m - lam| * c ^ 2) ≤ lam ^ 2 * t ^ 2 := by
    rw [← hsq, sq |m - lam|, ← mul_assoc]
    gcongr
  have h2 : g ^ 2 * c ^ 2 ≤ lam ^ 2 * t ^ 2 := by
    rw [← hsq]
    gcongr
  have h1' : |m - lam| * c ^ 2 ≤ lam ^ 2 * t ^ 2 / g := by rwa [le_div_iff₀' hg]
  have h2' : c ^ 2 ≤ lam ^ 2 * t ^ 2 / g ^ 2 := by rwa [le_div_iff₀' (by positivity)]
  refine ⟨h2'.trans_eq (by rw [div_pow, sq_abs]; ring), ?_⟩
  calc m * c ^ 2 ≤ (|m - lam| + |lam|) * c ^ 2 := by
        gcongr
        linarith [le_abs_self (m - lam), le_abs_self lam]
    _ ≤ lam ^ 2 * t ^ 2 / g + |lam| * (lam ^ 2 * t ^ 2 / g ^ 2) := by
        rw [add_mul]
        gcongr
    _ = _ := by ring

/-- The part of `x = S (λ j e)` outside the span of the discrete eigenvectors `wⱼ`, `j ∈ s`,
measured in `H` and in the energy, when `|μⱼ - λ| ≥ g` for `j ∉ s`. -/
private theorem exists_mem_span_energy_sub_le (hwL : ∀ j, w j ∈ L)
    (hspan : L ≤ span ℝ (Set.range w)) (hw : Orthonormal ℝ fun j ↦ P.inclusion (w j))
    (heq : ∀ j, ∀ v ∈ L, P.form (w j) v = μ j * ⟪P.inclusion (w j), P.inclusion v⟫_ℝ)
    {S : H →L[ℝ] V} (hS : P.IsSolutionMap L S) {lam g : ℝ} (hg : 0 < g) {s : Set κ}
    (hgap : ∀ j ∉ s, g ≤ |μ j - lam|) (e : V) :
    ∃ v ∈ span ℝ (w '' s),
      ‖P.inclusion (S (lam • P.inclusion e) - v)‖ ≤
        |lam| / g * ‖P.inclusion (e - S (lam • P.inclusion e))‖ ∧
      P.energy (S (lam • P.inclusion e) - v) ≤ (1 / g + |lam| / g ^ 2) * lam ^ 2 *
        ‖P.inclusion (e - S (lam • P.inclusion e))‖ ^ 2 := by
  classical
  have hxL := hS.apply_mem (lam • P.inclusion e)
  have hform (j : κ) := hS.form_apply (lam • P.inclusion e) (hwL j)
  set x := S (lam • P.inclusion e)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hspan hxL)
  rw [Finsupp.sum] at hc
  have hcoef (j : κ) : ⟪P.inclusion (w j), P.inclusion x⟫_ℝ = c j := by
    rw [← hw.inner_right_finsupp c j, Finsupp.linearCombination_apply, Finsupp.sum, ← hc]
    simp only [map_sum, map_smul]
  -- The discrete problem tested with `wⱼ`: `(μⱼ - λ) cⱼ = λ ⟪j wⱼ, j (e - x)⟫`.
  have hkey (j : κ) : (μ j - lam) * c j = lam * ⟪P.inclusion (w j), P.inclusion (e - x)⟫_ℝ := by
    have h := heq j x hxL
    rw [P.hermitian, star_trivial, hform, real_inner_smul_left, hcoef,
      real_inner_comm] at h
    rw [map_sub, inner_sub_right, hcoef]
    linarith
  have hsplit : x - ∑ j ∈ c.support with j ∈ s, c j • w j =
      ∑ j ∈ c.support with j ∉ s, c j • w j := by
    rw [← hc, ← Finset.sum_filter_add_sum_filter_not c.support (· ∈ s), add_sub_cancel_left]
  have hbessel : ∑ j ∈ c.support with j ∉ s, ⟪P.inclusion (w j), P.inclusion (e - x)⟫_ℝ ^ 2 ≤
      ‖P.inclusion (e - x)‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hw.sum_inner_products_le (P.inclusion (e - x)) (s := c.support.filter (· ∉ s))
  have hcoeff (j : κ) (hj : j ∈ c.support.filter (· ∉ s)) :=
    sq_le_and_mul_sq_le hg (hgap j (Finset.mem_filter.1 hj).2) (hkey j)
  refine ⟨∑ j ∈ c.support with j ∈ s, c j • w j, sum_mem fun j hj ↦ smul_mem _ _
    (subset_span ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩), ?_, ?_⟩ <;> rw [hsplit]
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [← real_inner_self_eq_norm_sq, map_sum]
    simp only [map_smul]
    rw [hw.inner_sum, mul_pow]
    simp only [conj_trivial, ← sq]
    calc _ ≤ ∑ j ∈ c.support with j ∉ s, (|lam| / g) ^ 2 *
          ⟪P.inclusion (w j), P.inclusion (e - x)⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ (hcoeff j hj).1
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          gcongr
  · rw [energy_sum_smul_eq hwL hw heq]
    calc _ ≤ ∑ j ∈ c.support with j ∉ s, (1 / g + |lam| / g ^ 2) * lam ^ 2 *
          ⟪P.inclusion (w j), P.inclusion (e - x)⟫_ℝ ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ (hcoeff j hj).2
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          gcongr

/-- **The eigenvector error on a fixed trial space.** Let `wⱼ` be discrete eigenvectors in `L`,
`a(wⱼ, v) = μⱼ ⟪j wⱼ, j v⟫` for `v ∈ L`, with orthonormal images `j wⱼ`, spanning `L`. Let
`α ‖u‖² ≤ a(u, u) + ω ‖j u‖²` on `L` with `α > 0` and `ω ≥ 0`, where `ω = 0` is coercivity on `L`,
and let `S` be a solution map on `L`. If `|μⱼ - λ| ≥ g > 0` for every `j ∉ s`, then for every
`e : V`, with `x = S (λ j e)`, some `v` in the span of the `wⱼ`, `j ∈ s`, satisfies

* `‖j (e - v)‖ ≤ (1 + |λ| / g) ‖j (e - x)‖`;
* `‖e - v‖ ≤ ‖e - x‖ + |λ| √((1 / g + (|λ| + ω) / g²) / α) ‖j (e - x)‖`.

If `e` is an eigenvector of eigenvalue `λ`, then `x` is its Galerkin approximation. -/
theorem exists_mem_span_norm_sub_le_of_le_abs_sub (hwL : ∀ j, w j ∈ L)
    (hspan : L ≤ span ℝ (Set.range w)) (hw : Orthonormal ℝ fun j ↦ P.inclusion (w j))
    (heq : ∀ j, ∀ v ∈ L, P.form (w j) v = μ j * ⟪P.inclusion (w j), P.inclusion v⟫_ℝ)
    {α ω : ℝ} (hα : 0 < α) (hω : 0 ≤ ω)
    (hcoer : ∀ u ∈ L, α * ‖u‖ ^ 2 ≤ P.energy u + ω * ‖P.inclusion u‖ ^ 2)
    {S : H →L[ℝ] V} (hS : P.IsSolutionMap L S) {lam g : ℝ} (hg : 0 < g) {s : Set κ}
    (hgap : ∀ j ∉ s, g ≤ |μ j - lam|) (e : V) :
    ∃ v ∈ span ℝ (w '' s),
      ‖P.inclusion (e - v)‖ ≤
        (1 + |lam| / g) * ‖P.inclusion (e - S (lam • P.inclusion e))‖ ∧
      ‖e - v‖ ≤ ‖e - S (lam • P.inclusion e)‖ + |lam| * √((1 / g + (|lam| + ω) / g ^ 2) / α) *
        ‖P.inclusion (e - S (lam • P.inclusion e))‖ := by
  obtain ⟨v, hv, hvH, hvE⟩ := exists_mem_span_energy_sub_le hwL hspan hw heq hS hg hgap e
  have hxL := hS.apply_mem (lam • P.inclusion e)
  set x := S (lam • P.inclusion e)
  have hvL : v ∈ L := span_le.2 (Set.image_subset_iff.2 fun j _ ↦ hwL j) hv
  have hsplit : e - v = (e - x) + (x - v) := by abel
  refine ⟨v, hv, ?_, ?_⟩
  · rw [hsplit, map_add, one_add_mul]
    exact (norm_add_le _ _).trans (by gcongr)
  · rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity), ← mul_le_mul_iff_right₀ hα]
    calc α * ‖x - v‖ ^ 2 ≤ P.energy (x - v) + ω * ‖P.inclusion (x - v)‖ ^ 2 :=
          hcoer _ (L.sub_mem hxL hvL)
      _ ≤ (1 / g + |lam| / g ^ 2) * lam ^ 2 * ‖P.inclusion (e - x)‖ ^ 2 +
          ω * (|lam| / g * ‖P.inclusion (e - x)‖) ^ 2 := by gcongr
      _ = _ := by
          rw [mul_pow, div_pow, sq_abs]
          field_simp
          ring

end Fixed

variable [CompleteSpace V] [CompleteSpace H]

/-! ### The eigenvector error -/

/-- **Discrete eigenvectors are as accurate as the Galerkin approximation.** For a compact form pair
on Hilbert spaces, let the solution operators on finite-dimensional trial spaces `L i` converge in
norm to that of a solution map `S₀` on `V`, `‖j ∘ S₀ - j ∘ S i‖ → 0` along `l`. For
`j < dim (L i)` let `w i j ∈ L i` be a discrete eigenvector for the `j`-th Ritz value
`μ = rayleighMinMax (L i) j`, that is `a(w i j, v) = μ ⟪j (w i j), j v⟫` for `v ∈ L i`, with
orthonormal images in `H`. For every real `λ` there is `C` such that eventually along `l`, for every
`e : V`, some combination `v` of the `w i j` with `rayleighMinMax ⊤ j = λ` satisfies both
`‖j (e - v)‖ ≤ C ‖j (e - S i (λ j e))‖` and `‖e - v‖ ≤ C ‖e - S i (λ j e)‖`. For an eigenvector `e`
of eigenvalue `λ`, the right sides are the errors in `H` and in `V` of its Galerkin approximation.
The form need not be coercive. -/
theorem exists_eventually_exists_mem_span_norm_sub_le (P : CompactFormPair ℝ V H)
    {ι : Type*} {l : Filter ι} {L : ι → Submodule ℝ V} [∀ i, FiniteDimensional ℝ (L i)]
    {S₀ : H →L[ℝ] V} (hS₀ : P.IsSolutionMap ⊤ S₀) {S : ι → H →L[ℝ] V}
    (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0))
    {w : ι → ℕ → V} (hwL : ∀ i, ∀ j < finrank ℝ (L i), w i j ∈ L i)
    (hw : ∀ i, Orthonormal ℝ fun j : Fin (finrank ℝ (L i)) ↦ P.inclusion (w i j))
    (heq : ∀ i, ∀ j < finrank ℝ (L i), ∀ v ∈ L i, P.form (w i j) v =
      P.rayleighMinMax (L i) j * ⟪P.inclusion (w i j), P.inclusion v⟫_ℝ) (lam : ℝ) :
    ∃ C, ∀ᶠ i in l, ∀ e : V,
      ∃ v ∈ span ℝ (w i '' {j | j < finrank ℝ (L i) ∧ P.rayleighMinMax ⊤ j = lam}),
        ‖P.inclusion (e - v)‖ ≤ C * ‖P.inclusion (e - S i (lam • P.inclusion e))‖ ∧
        ‖e - v‖ ≤ C * ‖e - S i (lam • P.inclusion e)‖ := by
  obtain ⟨g, hg, hsep⟩ := P.exists_pos_eventually_le_abs_rayleighMinMax_sub hS₀ hS hconv lam
  obtain ⟨α, hα, ω, hω⟩ := P.exists_mul_norm_sq_le_energy_add
  set K := |lam| * √((1 / g + (|lam| + max ω 0) / g ^ 2) / α)
  refine ⟨max (1 + |lam| / g) (1 + K * ‖P.inclusion‖), hsep.mono fun i hi e ↦ ?_⟩
  -- The discrete eigenvectors are linearly independent, so they span `L i`.
  have hspan : L i ≤ span ℝ (Set.range fun j : Fin (finrank ℝ (L i)) ↦ w i j) := by
    refine (eq_of_le_of_finrank_eq (span_le.2 ?_) (by
      simpa using finrank_span_eq_card (linearIndependent_of_orthonormal_inclusion (hw i)))).ge
    exact Set.range_subset_iff.2 fun j ↦ hwL i j j.isLt
  have hdim (j : ℕ) (hj : j < finrank ℝ (L i)) : ∃ M ≤ L i, finrank ℝ M = j + 1 := by
    obtain ⟨M, hML, hM⟩ := exists_le_rank_eq (M := L i) (k := j + 1)
      (by rw [← finrank_eq_rank]; exact_mod_cast hj)
    exact ⟨M, hML, finrank_eq_of_rank_eq hM⟩
  obtain ⟨v, hv, hvH, hvV⟩ := exists_mem_span_norm_sub_le_of_le_abs_sub
    (fun j : Fin (finrank ℝ (L i)) ↦ hwL i j j.isLt) hspan (hw i) (fun j ↦ heq i j j.isLt) hα
    (le_max_right ω 0) (fun u _ ↦ (hω u).trans (by gcongr; exact le_max_left _ _)) (hS i) hg
    (s := {j | P.rayleighMinMax ⊤ j = lam}) (fun j hj ↦ hi j (hdim j j.isLt) hj) e
  refine ⟨v, span_mono ?_ hv, hvH.trans (by gcongr; exact le_max_left _ _), hvV.trans ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, ⟨j.isLt, hj⟩, rfl⟩
  · calc _ ≤ ‖e - S i (lam • P.inclusion e)‖ +
          K * (‖P.inclusion‖ * ‖e - S i (lam • P.inclusion e)‖) := by
          gcongr
          exact P.inclusion.le_opNorm _
      _ = (1 + K * ‖P.inclusion‖) * ‖e - S i (lam • P.inclusion e)‖ := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- **The eigenvector error of a Galerkin method** (Boffi, Theorem 9.13). Let the solution
operators on finite-dimensional trial spaces `L i` converge in norm, `‖j ∘ S₀ - j ∘ S i‖ → 0`
along `l`, for a coercive pair on Hilbert spaces. For `j < dim (L i)` let `w i j ∈ L i` be a
discrete eigenvector for the `j`-th Ritz value of `L i`, with orthonormal images in `H`. For every
real `λ` with variational eigenspace `E` there is `C` such that eventually along `l` every `e ∈ E`
is approximated by some combination `v` of the `w i j` with `rayleighMinMax ⊤ j = λ`, with
`‖e - v‖ ≤ C δ(E, L i) ‖e‖`, where `δ(E, L i)` is the directed gap in `V`. If `λ` is the `k`-th
eigenvalue `rayleighMinMax ⊤ k` and has exactly the positions `k, …, k + m - 1`, these are the
discrete eigenvectors `w i k, …, w i (k + m - 1)`. -/
theorem exists_mem_span_norm_sub_le (P : CompactFormPair ℝ V H) {α : ℝ}
    (hα : 0 < α) (hcoer : ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u) {ι : Type*} {l : Filter ι}
    {L : ι → Submodule ℝ V} [∀ i, FiniteDimensional ℝ (L i)] {S₀ : H →L[ℝ] V}
    (hS₀ : P.IsSolutionMap ⊤ S₀) {S : ι → H →L[ℝ] V} (hS : ∀ i, P.IsSolutionMap (L i) (S i))
    (hconv : Tendsto (fun i ↦ ‖P.inclusion ∘L S₀ - P.inclusion ∘L S i‖) l (𝓝 0))
    {w : ι → ℕ → V} (hwL : ∀ i, ∀ j < finrank ℝ (L i), w i j ∈ L i)
    (hw : ∀ i, Orthonormal ℝ fun j : Fin (finrank ℝ (L i)) ↦ P.inclusion (w i j))
    (heq : ∀ i, ∀ j < finrank ℝ (L i), ∀ v ∈ L i, P.form (w i j) v =
      P.rayleighMinMax (L i) j * ⟪P.inclusion (w i j), P.inclusion v⟫_ℝ) (lam : ℝ) :
    ∃ C, ∀ᶠ i in l, ∀ e ∈ P.formEigenspace lam,
      ∃ v ∈ span ℝ (w i '' {j | j < finrank ℝ (L i) ∧ P.rayleighMinMax ⊤ j = lam}),
        ‖e - v‖ ≤ C * directedGap (P.formEigenspace lam) (L i) * ‖e‖ := by
  obtain ⟨C, hC⟩ :=
    P.exists_eventually_exists_mem_span_norm_sub_le hS₀ hS hconv hwL hw heq lam
  refine ⟨|C| * √(‖P.form‖ / α), hC.mono fun i hi e he ↦ ?_⟩
  obtain ⟨v, hv, -, hvV⟩ := hi e
  refine ⟨v, hv, hvV.trans ?_⟩
  have hcea := P.norm_solutionMap_apply_sub_le_directedGap hα hcoer (hS i) he
  rw [norm_sub_rev] at hcea
  calc C * ‖e - S i (lam • P.inclusion e)‖
      ≤ |C| * (√(‖P.form‖ / α) * directedGap (P.formEigenspace lam) (L i) * ‖e‖) := by
        gcongr
        exact le_abs_self C
    _ = _ := by ring

end CompactFormPair

end TauCeti
