/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Hashimoto
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import TauCeti.Combinatorics.SimpleGraph.Ihara.Regular

/-!
# Ramanujan graphs and the Riemann hypothesis for the Ihara zeta function

Let `G` be a finite `(q + 1)`-regular simple graph with adjacency eigenvalues `λ_v` (counted with
multiplicity, indexed by the vertices) and Hashimoto matrix `B`. The graph `G` is *Ramanujan* for
the parameter `q` (`SimpleGraph.IsRamanujan G q`) when every nontrivial adjacency eigenvalue
`|λ_v| ≠ q + 1` satisfies `|λ_v| ≤ 2 √q`; both `q + 1` and `-(q + 1)` are exempt. Its Ihara zeta
function `ζ(u) = det (1 - u B)⁻¹` *satisfies the Riemann hypothesis*
(`SimpleGraph.SatisfiesRiemannHypothesis G q`) when every complex `s` in the critical strip
`0 < Re s < 1` with `det (1 - q ^ (-s) B) = 0` lies on the critical line `Re s = 1 / 2`.

Under the change of variables `u = q ^ (-s)` for `q ≥ 2`, the critical strip `0 < Re s < 1`
corresponds onto the open annulus `q⁻¹ < ‖u‖ < 1` and the critical line `Re s = 1 / 2` to the
circle `‖u‖ = (√q)⁻¹` (`SimpleGraph.satisfiesRiemannHypothesis_iff_forall_norm_eq_inv_sqrt`).
From `SimpleGraph.charpolyRev_hashimotoMatrix_of_isRegularOfDegree`, evaluating in any
`ℝ`-algebra gives `det (1 - u B) = (1 - u²) ^ (e - n) ∏ᵥ (1 - λ_v u + q u²)` for `q ≥ 1`. Every
adjacency eigenvalue satisfies `|λ_v| ≤ q + 1`, so the roots of `1 - λ_v u + q u²` split into three
regimes:

* `|λ_v| = q + 1`: the roots are `±1` and `±q⁻¹`, lying on the boundary of the annulus.
* `|λ_v| ≤ 2 √q`: the roots are complex conjugates or a double real root, of modulus `(√q)⁻¹`.
* `2 √q < |λ_v| < q + 1`: the roots are distinct real numbers in the open annulus whose moduli
  differ from `(√q)⁻¹`, giving a zero off the critical line.

For `q = 0`, every `1`-regular graph is a disjoint union of edges, so `A² = 1` (all `|λ_v| = 1`)
and `B = 0` (`det (1 - u B) = 1`), making both properties hold vacuously. Thus Ihara's equivalence
holds for all `q ≠ 1`, without any connectivity hypothesis. For `q = 1`, `C₅` is Ramanujan while
`1 ^ (-s) = 1` produces zeros of `det (1 - B)` throughout the strip.

## Main definitions

* `SimpleGraph.IsRamanujan`: every adjacency eigenvalue with `|λ| ≠ q + 1` satisfies
  `|λ| ≤ 2 √q`.
* `SimpleGraph.SatisfiesRiemannHypothesis`: every `s : ℂ` with `0 < Re s < 1` and
  `det (1 - q ^ (-s) • B) = 0` satisfies `Re s = 1 / 2`.

## Main results

* `SimpleGraph.det_one_sub_smul_hashimotoMatrix_eq_prod_of_isRegularOfDegree`: for a
  `(q + 1)`-regular graph with `1 ≤ q` and any `ℝ`-algebra `R`,
  `det (1 - u • B) = (1 - u²) ^ (e - n) ∏ᵥ (1 - λ_v u + q u²)`.
* `SimpleGraph.satisfiesRiemannHypothesis_iff_forall_norm_eq_inv_sqrt`: for `2 ≤ q`, the Riemann
  hypothesis is equivalent to every zero of `det (1 - u • B)` in the open annulus
  `q⁻¹ < ‖u‖ < 1` having modulus `(√q)⁻¹`.
* `SimpleGraph.isRamanujan_iff_forall_norm_eq_inv_sqrt`: a `(q + 1)`-regular graph is Ramanujan
  iff every zero of `det (1 - u • B)` in `q⁻¹ < ‖u‖ < 1` has modulus `(√q)⁻¹`.
* `SimpleGraph.isRamanujan_iff_satisfiesRiemannHypothesis`: **Ihara's theorem**, stating that a
  `(q + 1)`-regular graph with `q ≠ 1` is Ramanujan iff its Ihara zeta function satisfies the
  Riemann hypothesis.

## References

* A. Terras, *A Stroll Through the Garden of Graph Zeta Functions*, draft of 29 December 2009:
  Definition 4 (p. 10), Definition 16 and Theorem 3 (§7, pp. 27–28). The book *Zeta Functions of
  Graphs: A Stroll through the Garden* (Cambridge University Press, 2011) grew from this draft.
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The Ramanujan property** for parameter `q`: every adjacency eigenvalue `λ` of `G` with
`|λ| ≠ q + 1` satisfies `|λ| ≤ 2 √q`. Both `q + 1` and `-(q + 1)` are exempt, so bipartite
`(q + 1)`-regular graphs with eigenvalue `-(q + 1)` are included. -/
def IsRamanujan (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Prop :=
  ∀ v, |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ q + 1 →
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ 2 * Real.sqrt q

/-- **The Riemann hypothesis for the Ihara zeta function** at parameter `q`: every complex `s` in
the critical strip `0 < Re s < 1` satisfying `det (1 - q ^ (-s) • B) = 0` lies on the critical
line `Re s = 1 / 2`. -/
def SatisfiesRiemannHypothesis (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    Matrix.det (1 - (q : ℂ) ^ (-s) • G.hashimotoMatrix ℂ) = 0 → s.re = 1 / 2

/-- For `1 < q`, if `|λ| = q + 1`, any complex root of `1 - λ u + q u²` has modulus `1` or
`q⁻¹`. -/
private lemma norm_eq_one_or_inv_of_quadratic_eq_zero {q lam : ℝ} (hq : 0 < q)
    (hlam : |lam| = q + 1) {u : ℂ} (hu : 1 - (lam : ℂ) * u + (q : ℂ) * u ^ 2 = 0) :
    ‖u‖ = 1 ∨ ‖u‖ = q⁻¹ := by
  have hfac : (1 - u) * (1 - (q : ℂ) * u) = 0 ∨ (1 + u) * (1 + (q : ℂ) * u) = 0 := by
    rcases eq_or_eq_neg_of_abs_eq hlam with rfl | rfl
    · left
      push_cast at hu
      linear_combination hu
    · right
      push_cast at hu
      linear_combination hu
  rcases hfac with h | h
  · rcases mul_eq_zero.1 h with h1 | h2
    · left
      have : u = 1 := by linear_combination -h1
      simp [this]
    · right
      have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
      have : u = (q : ℂ)⁻¹ := by
        apply mul_left_cancel₀ hq'
        rw [mul_inv_cancel₀ hq']
        linear_combination -h2
      rw [this, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq.le]
  · rcases mul_eq_zero.1 h with h1 | h2
    · left
      have : u = -1 := by linear_combination h1
      simp [this]
    · right
      have hq' : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
      have : u = -((q : ℂ)⁻¹) := by
        apply mul_left_cancel₀ hq'
        rw [mul_neg, mul_inv_cancel₀ hq']
        linear_combination h2
      rw [this, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq.le]

/-- For `0 < q` and `|λ| ≤ 2 √q`, every complex root of `1 - λ u + q u²` has modulus `(√q)⁻¹`. -/
private lemma norm_eq_inv_sqrt_of_quadratic_eq_zero {q lam : ℝ} (hq : 0 < q)
    (hlam : |lam| ≤ 2 * Real.sqrt q) {u : ℂ} (hu : 1 - (lam : ℂ) * u + (q : ℂ) * u ^ 2 = 0) :
    ‖u‖ = (Real.sqrt q)⁻¹ := by
  have hsq : q * ‖u‖ ^ 2 = 1 := by
    by_cases him : u.im = 0
    · have huR : u = (u.re : ℂ) := Complex.ext rfl (by simp [him])
      have hreal : 1 - lam * u.re + q * u.re ^ 2 = 0 := by
        have h := congrArg Complex.re hu
        simp [him, sq] at h
        linarith
      have hlam2 : lam ^ 2 ≤ 4 * q := by
        have h1 : |lam| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg lam) (by positivity)).2 hlam
        rw [sq_abs, mul_pow, Real.sq_sqrt hq.le] at h1
        linarith
      have hdisc : (2 * q * u.re - lam) ^ 2 = lam ^ 2 - 4 * q := by nlinarith
      have hnorm : ‖u‖ = |u.re| := by
        conv_lhs => rw [huR]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm, sq_abs]
      nlinarith [sq_nonneg (2 * q * u.re - lam)]
    · have hconj : 1 - (lam : ℂ) * starRingEnd ℂ u + (q : ℂ) * starRingEnd ℂ u ^ 2 = 0 := by
        simpa using congrArg (starRingEnd ℂ) hu
      have hdiff : (u - starRingEnd ℂ u) * ((q : ℂ) * (u + starRingEnd ℂ u) - lam) = 0 := by
        linear_combination hu - hconj
      have hne : u - starRingEnd ℂ u ≠ 0 := by
        intro h
        have him0 : u.im + u.im = 0 := by simpa [sub_neg_eq_add] using congrArg Complex.im h
        exact him (by linarith)
      have hsum : (q : ℂ) * (u + starRingEnd ℂ u) = lam :=
        sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_left hne)
      have hmul : (q : ℂ) * (u * starRingEnd ℂ u) = 1 := by
        linear_combination -hu + u * hsum
      have hnorm : u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnorm, ← Complex.ofReal_mul] at hmul
      exact_mod_cast hmul
  have hsqrt : Real.sqrt q * ‖u‖ = 1 := by
    have h1 : (Real.sqrt q * ‖u‖) ^ 2 = 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le, hsq, one_pow]
    have h2 := sq_eq_sq₀ (by positivity) zero_le_one |>.1 h1
    exact h2
  exact eq_inv_of_mul_eq_one_right hsqrt

/-- For `1 < q` and `2 √q < |λ| < q + 1`, the quadratic `1 - λ u + q u²` has a real root in the
open annulus `q⁻¹ < |u| < 1` whose modulus exceeds `(√q)⁻¹`. -/
private lemma exists_root_annulus_of_two_sqrt_lt {q lam : ℝ} (hq : 1 < q)
    (hlo : 2 * Real.sqrt q < |lam|) (hhi : |lam| < q + 1) :
    ∃ u : ℂ, 1 - (lam : ℂ) * u + (q : ℂ) * u ^ 2 = 0 ∧
      q⁻¹ < ‖u‖ ∧ ‖u‖ < 1 ∧ ‖u‖ ≠ (Real.sqrt q)⁻¹ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdisc_pos : 0 < lam ^ 2 - 4 * q := by
    have h1 : (2 * Real.sqrt q) ^ 2 < |lam| ^ 2 :=
      (sq_lt_sq₀ (by positivity) (abs_nonneg lam)).2 hlo
    rw [sq_abs, mul_pow, Real.sq_sqrt hq0.le] at h1
    linarith
  set d := Real.sqrt (lam ^ 2 - 4 * q)
  have hd_sq : d ^ 2 = lam ^ 2 - 4 * q := Real.sq_sqrt hdisc_pos.le
  set r := (|lam| + d) / (2 * q)
  have hr_gt_inv_sqrt : (Real.sqrt q)⁻¹ < r := by
    have heq : (Real.sqrt q)⁻¹ = 2 * Real.sqrt q / (2 * q) := by
      field_simp [(Real.sqrt_pos.2 hq0).ne', hq0.ne']
      linarith [Real.sq_sqrt hq0.le]
    rw [heq]
    exact div_lt_div_of_pos_right (by linarith [Real.sqrt_pos.2 hdisc_pos]) (by positivity)
  have hinv_lt_inv_sqrt : q⁻¹ < (Real.sqrt q)⁻¹ := by
    rw [inv_lt_inv₀ hq0 (Real.sqrt_pos.2 hq0)]
    nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_pos.2 hq0]
  have hr_lt_one : r < 1 := by
    rw [div_lt_one (by positivity)]
    have hlt : d ^ 2 < (2 * q - |lam|) ^ 2 := by rw [hd_sq, ← sq_abs lam]; nlinarith
    linarith [(sq_lt_sq₀ (Real.sqrt_nonneg _) (by linarith)).1 hlt]
  set x : ℝ := if 0 ≤ lam then r else -r
  have hx_abs : |x| = r := by
    have hr0 : 0 < r := (inv_pos.2 hq0).trans (hinv_lt_inv_sqrt.trans hr_gt_inv_sqrt)
    by_cases h : 0 ≤ lam <;> simp [x, h, abs_of_pos hr0]
  have hx_root : 1 - lam * x + q * x ^ 2 = 0 := by
    have hmul : lam * x = |lam| * r := by
      by_cases h : 0 ≤ lam
      · simp [x, h, abs_of_nonneg h]
      · simp [x, h, abs_of_neg (lt_of_not_ge h)]
    have hx2 : x ^ 2 = r ^ 2 := by by_cases h : 0 ≤ lam <;> simp [x, h]
    rw [hmul, hx2]
    dsimp [r]
    field_simp [hq0.ne']
    nlinarith [hd_sq, sq_abs lam]
  refine ⟨(x : ℂ), by exact_mod_cast hx_root, ?_, ?_, ?_⟩ <;>
    rw [Complex.norm_real, Real.norm_eq_abs, hx_abs]
  · exact hinv_lt_inv_sqrt.trans hr_gt_inv_sqrt
  · exact hr_lt_one
  · exact hr_gt_inv_sqrt.ne'

/-- For `1 < q`, the map `s ↦ q ^ (-s)` sends the open strip `0 < Re s < 1` onto the open annulus
`q⁻¹ < ‖u‖ < 1`, mapping `Re s = 1 / 2` to `‖u‖ = (√q)⁻¹`. -/
private lemma exists_cpow_neg_eq_of_norm_pos {q : ℝ} (hq : 1 < q) {u : ℂ} (hu : u ≠ 0) :
    ∃ s : ℂ, (q : ℂ) ^ (-s) = u ∧ s.re = -Real.log ‖u‖ / Real.log q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlog_pos : 0 < Real.log q := Real.log_pos hq
  refine ⟨-Complex.log u / (Real.log q : ℂ), ?_, ?_⟩
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq0.ne'),
      ← Complex.ofReal_log hq0.le, neg_div, neg_neg,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hlog_pos.ne'), Complex.exp_log hu]
  · rw [Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]

/-- Every adjacency eigenvalue of a `d`-regular graph has absolute value at most `d`. -/
private lemma abs_eigenvalues_le_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hG : G.IsRegularOfDegree d) (v : V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≤ d := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hmem := G.abs_adjEigenvalues_le_maxDegree (e.symm v)
  rw [G.adjEigenvalues_def, ← (G.isHermitian_adjMatrix ℝ).eigenvalues_apply_equivOfCardEq,
    Equiv.apply_symm_apply] at hmem
  have : Nonempty V := ⟨v⟩
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  have hmax : G.maxDegree = d := hw.trans (hG w)
  exact hmem.trans (by exact_mod_cast hmax.le)

/-- For a `1`-regular graph, the Hashimoto matrix vanishes and every adjacency eigenvalue has
absolute value `1`. -/
private lemma hashimotoMatrix_eq_zero_of_isRegularOfDegree_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) {R : Type*} [Zero R] [One R] :
    G.hashimotoMatrix R = 0 := by
  ext a b
  rw [hashimotoMatrix_apply, Matrix.zero_apply]
  split_ifs with h
  · exfalso
    have h1 : a.fst ∈ G.neighborFinset a.snd := (mem_neighborFinset ..).2 a.adj.symm
    have h2 : b.snd ∈ G.neighborFinset a.snd := (mem_neighborFinset ..).2 (h.1 ▸ b.adj)
    have hcard : #(G.neighborFinset a.snd) = 1 := by
      rw [card_neighborFinset_eq_degree, hG a.snd]
    have heq : a.fst = b.snd := Finset.card_le_one.1 hcard.le a.fst h1 b.snd h2
    exact h.2 ((Dart.ext_iff b a.symm).2 (Prod.ext h.1.symm heq.symm))
  · rfl

/-- For a `1`-regular graph, the square of the adjacency matrix is the identity, so every
adjacency eigenvalue has absolute value `1`. -/
private lemma abs_eigenvalues_eq_one_of_isRegularOfDegree_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) (v : V) :
    |(G.isHermitian_adjMatrix ℝ).eigenvalues v| = 1 := by
  have hsq : G.adjMatrix ℝ ^ 2 = 1 := by
    ext x y
    rw [pow_two, Matrix.mul_apply, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      simpa only [↓reduceIte, ← pow_two, G.adjMatrix_mul_self_apply_self, hG x, Nat.cast_one] using
        (by rw [← Matrix.mul_apply, G.adjMatrix_mul_self_apply_self, hG x, Nat.cast_one] :
          ∑ z, G.adjMatrix ℝ x z * G.adjMatrix ℝ z x = 1)
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hxz : G.Adj x z
      · by_cases hzy : G.Adj z y
        · exfalso
          have h1 : x ∈ G.neighborFinset z := (mem_neighborFinset ..).2 hxz.symm
          have h2 : y ∈ G.neighborFinset z := (mem_neighborFinset ..).2 hzy
          have hcard : #(G.neighborFinset z) = 1 := by
            rw [card_neighborFinset_eq_degree, hG z]
          exact hxy (Finset.card_le_one.1 hcard.le x h1 y h2)
        · simp [adjMatrix_apply, hzy]
      · simp [adjMatrix_apply, hxz]
  have heig : ((G.isHermitian_adjMatrix ℝ).eigenvalues v) ^ 2 = 1 := by
    have hvec := (G.isHermitian_adjMatrix ℝ).mulVec_eigenvectorBasis v
    have h2 : (G.adjMatrix ℝ ^ 2) *ᵥ ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis v).ofLp =
        ((G.isHermitian_adjMatrix ℝ).eigenvalues v ^ 2) •
          ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis v).ofLp := by
      rw [pow_two, ← Matrix.mulVec_mulVec, hvec, Matrix.mulVec_smul, hvec, smul_smul, pow_two]
    rw [hsq, Matrix.one_mulVec] at h2
    have hne : ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis v).ofLp ≠ 0 := by
      intro h0
      have hn := (G.isHermitian_adjMatrix ℝ).eigenvectorBasis.orthonormal.1 v
      have h0' : (G.isHermitian_adjMatrix ℝ).eigenvectorBasis v = 0 := by
        ext w
        exact congrFun h0 w
      rw [h0', norm_zero] at hn
      norm_num at hn
    have hsub : ((G.isHermitian_adjMatrix ℝ).eigenvalues v ^ 2 - 1) •
        ((G.isHermitian_adjMatrix ℝ).eigenvectorBasis v).ofLp = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hne)
  exact (sq_eq_one_iff.1 (by rwa [sq_abs])).resolve_right
    (by linarith [abs_nonneg ((G.isHermitian_adjMatrix ℝ).eigenvalues v)])

/-- **Eigenvalue factorization of `det (1 - u • B)` for a regular graph.** If `G` is
`(q + 1)`-regular with `1 ≤ q`, then in any commutative `ℝ`-algebra `R` (in particular `ℝ` or `ℂ`)
and for every `u : R`,
`det (1 - u • B) = (1 - u²) ^ (e - n) ∏ᵥ (1 - λ_v u + q u²)`. -/
theorem det_one_sub_smul_hashimotoMatrix_eq_prod_of_isRegularOfDegree
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hG : G.IsRegularOfDegree (q + 1))
    (hq : 1 ≤ q) {R : Type*} [CommRing R] [Algebra ℝ R] (u : R) :
    Matrix.det (1 - u • G.hashimotoMatrix R) =
      (1 - u ^ 2) ^ (#G.edgeFinset - Fintype.card V) *
        ∏ v, (1 - algebraMap ℝ R ((G.isHermitian_adjMatrix ℝ).eigenvalues v) * u +
          (q : R) * u ^ 2) := by
  have hpoly :=
    congrArg (Polynomial.aeval u) (charpolyRev_hashimotoMatrix_of_isRegularOfDegree hG hq)
  have hlhs : Polynomial.aeval u (G.hashimotoMatrix ℝ).charpolyRev =
      Matrix.det (1 - u • G.hashimotoMatrix R) := by
    rw [Matrix.charpolyRev, AlgHom.map_det]
    congr 1
    ext a b
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, hashimotoMatrix_apply]
    split_ifs <;> simp
  rw [hlhs] at hpoly
  simpa only [map_mul, map_pow, map_prod, map_add, map_sub, map_one, aeval_C, aeval_X,
    map_natCast] using hpoly

/-- **Annulus reformulation of the Riemann hypothesis.** For any finite simple graph `G` and any
`2 ≤ q`, the Riemann hypothesis `G.SatisfiesRiemannHypothesis q` holds iff every complex zero `u`
of `det (1 - u • B)` in the open annulus `q⁻¹ < ‖u‖ < 1` has modulus `(√q)⁻¹`. -/
theorem satisfiesRiemannHypothesis_iff_forall_norm_eq_inv_sqrt
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} (hq : 2 ≤ q) :
    G.SatisfiesRiemannHypothesis q ↔
      ∀ u : ℂ, (q : ℝ)⁻¹ < ‖u‖ → ‖u‖ < 1 →
        Matrix.det (1 - u • G.hashimotoMatrix ℂ) = 0 → ‖u‖ = (Real.sqrt q)⁻¹ := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hq1
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  constructor
  · intro hRH u hlo hhi hdet
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hlo
      linarith [inv_pos.2 hq0]
    obtain ⟨s, hsu, hsre⟩ := exists_cpow_neg_eq_of_norm_pos hq1 hu0
    have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hs0 : 0 < s.re := by
      rw [hsre]
      exact div_pos (neg_pos.2 (Real.log_neg hnorm_pos hhi)) hlog_pos
    have hs1 : s.re < 1 := by
      rw [hsre, div_lt_one hlog_pos]
      have := Real.log_lt_log (inv_pos.2 hq0) hlo
      rw [Real.log_inv] at this
      linarith
    have hsu' : (q : ℂ) ^ (-s) = u := by simpa only [Complex.ofReal_natCast] using hsu
    have hhalf : s.re = 1 / 2 := hRH s hs0 hs1 (by rwa [hsu'])
    rw [← hsu, Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, hhalf,
      Real.rpow_neg hq0.le, Real.sqrt_eq_rpow]
  · intro hU s hs0 hs1 hdet
    set u := (q : ℂ) ^ (-s)
    have hnorm : ‖u‖ = (q : ℝ) ^ (-s.re) := by
      simpa only [u, Complex.ofReal_natCast, Complex.neg_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos hq0 (-s)
    have hlo : (q : ℝ)⁻¹ < ‖u‖ := by
      rw [hnorm, ← Real.rpow_neg_one (q : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
    have hhi : ‖u‖ < 1 := by
      rw [hnorm, ← Real.rpow_zero (q : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
    have heq : (q : ℝ) ^ (-s.re) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← hnorm, hU u hlo hhi hdet, Real.sqrt_eq_rpow, Real.rpow_neg hq0.le]
    have hre := (Real.rpow_right_inj hq0 hq1.ne').1 heq
    linarith

/-- **Annulus characterization of Ramanujan regular graphs.** A `(q + 1)`-regular graph is
Ramanujan iff every complex zero of `det (1 - u • B)` in the open annulus `q⁻¹ < ‖u‖ < 1` has
modulus `(√q)⁻¹`. -/
theorem isRamanujan_iff_forall_norm_eq_inv_sqrt {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hG : G.IsRegularOfDegree (q + 1)) :
    G.IsRamanujan q ↔
      ∀ u : ℂ, (q : ℝ)⁻¹ < ‖u‖ → ‖u‖ < 1 →
        Matrix.det (1 - u • G.hashimotoMatrix ℂ) = 0 → ‖u‖ = (Real.sqrt q)⁻¹ := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨fun _ u _ _ hdet ↦ ?_, fun _ v hv ↦ ?_⟩
    · rw [hashimotoMatrix_eq_zero_of_isRegularOfDegree_one hG, smul_zero, sub_zero,
        Matrix.det_one] at hdet
      exact absurd hdet one_ne_zero
    · exact absurd (abs_eigenvalues_eq_one_of_isRegularOfDegree_one hG v) (by simpa using hv)
  rcases eq_or_ne q 1 with rfl | hq1
  · refine ⟨fun _ u hlo hhi _ ↦ by norm_num at hlo; linarith, fun _ v _ ↦ ?_⟩
    have hle := abs_eigenvalues_le_of_isRegularOfDegree hG v
    norm_num at hle ⊢
    exact hle
  have hq2 : 2 ≤ q := by omega
  have hqR1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hqR0 : (0 : ℝ) < (q : ℝ) := zero_lt_one.trans hqR1
  constructor
  · intro hRam u hlo hhi hdet
    rw [det_one_sub_smul_hashimotoMatrix_eq_prod_of_isRegularOfDegree hG (by omega) u] at hdet
    have h1u : 1 - u ^ 2 ≠ 0 := by
      intro h
      have hsq : ‖u‖ ^ 2 = 1 := by
        rw [← norm_pow, sub_eq_zero.1 h |>.symm, norm_one]
      nlinarith [norm_nonneg u]
    have hprod : ∏ v, (1 - ((G.isHermitian_adjMatrix ℝ).eigenvalues v : ℂ) * u +
        (q : ℂ) * u ^ 2) = 0 := by
      simpa using (mul_eq_zero.1 hdet).resolve_left (pow_ne_zero _ h1u)
    obtain ⟨v, -, hv⟩ := Finset.prod_eq_zero_iff.1 hprod
    have hne : |(G.isHermitian_adjMatrix ℝ).eigenvalues v| ≠ (q : ℝ) + 1 := by
      intro heq
      rcases norm_eq_one_or_inv_of_quadratic_eq_zero hqR0 heq hv with h | h <;> linarith
    exact norm_eq_inv_sqrt_of_quadratic_eq_zero hqR0 (hRam v hne) hv
  · intro hU v hne
    by_contra! hgt
    have hle := abs_eigenvalues_le_of_isRegularOfDegree hG v
    have hlt : |(G.isHermitian_adjMatrix ℝ).eigenvalues v| < (q : ℝ) + 1 :=
      lt_of_le_of_ne (by exact_mod_cast hle) hne
    obtain ⟨u, hu, hlo, hhi, hneq⟩ := exists_root_annulus_of_two_sqrt_lt hqR1 hgt hlt
    have hdet : Matrix.det (1 - u • G.hashimotoMatrix ℂ) = 0 := by
      rw [det_one_sub_smul_hashimotoMatrix_eq_prod_of_isRegularOfDegree hG (by omega) u]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v) (by simpa using hu))
    exact hneq (hU u hlo hhi hdet)

/-- **Ihara's theorem (Ramanujan property iff Riemann hypothesis).** A `(q + 1)`-regular finite
simple graph with `q ≠ 1` is Ramanujan iff its Ihara zeta function satisfies the Riemann
hypothesis. No connectivity assumption is needed; for `q = 1` the cycle `C₅` is Ramanujan while
`1 ^ (-s) = 1` gives zeros of `det (1 - B)` across the entire strip. -/
theorem isRamanujan_iff_satisfiesRiemannHypothesis {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : ℕ} (hq : q ≠ 1) (hG : G.IsRegularOfDegree (q + 1)) :
    G.IsRamanujan q ↔ G.SatisfiesRiemannHypothesis q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · refine ⟨fun _ s _ _ hdet ↦ ?_, fun _ v hv ↦ ?_⟩
    · rw [hashimotoMatrix_eq_zero_of_isRegularOfDegree_one hG, smul_zero, sub_zero,
        Matrix.det_one] at hdet
      exact absurd hdet one_ne_zero
    · exact absurd (abs_eigenvalues_eq_one_of_isRegularOfDegree_one hG v) (by simpa using hv)
  exact (isRamanujan_iff_forall_norm_eq_inv_sqrt hG).trans
    (satisfiesRiemannHypothesis_iff_forall_norm_eq_inv_sqrt (by omega)).symm

end SimpleGraph
