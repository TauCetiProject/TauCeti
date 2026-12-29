/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.NonlinearEigenvalue.JordanChain
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Keldysh's theorem at one eigenvalue

Let `F` be a square matrix function with entries analytic at `a`, and let `v` be a complete system
of Jordan chains of `F` at `a`, with partial multiplicities `l`. Keldysh's theorem describes the
pole of `F(z)⁻¹` at `a`: there are left Jordan chains `w` of the same lengths such that

`F(z)⁻¹ - ∑ j, ∑ k ∈ [1, l j], (z - a)⁻ᵏ ∑ i ≤ l j - k, v j i (w j (l j - k - i))ᴴ`

extends analytically to `a`. The matrices `F(z)` with `z ≠ a` near `a` are invertible; this need not
be assumed, because the existence of a complete system already excludes a determinant that vanishes
identically near `a`.

The result holds over every nontrivially normed field with an additive involution `star`, the
conjugation when the field is `ℝ` or `ℂ`. Complete systems exist by
`TauCeti.exists_isCompleteJordanSystem`.

## Main results

* `TauCeti.IsCompleteJordanSystem.eventually_det_ne_zero`: an analytic matrix function with a
  complete system of Jordan chains at `a` is invertible near `a`, off `a`.
* `TauCeti.IsCompleteJordanSystem.keldysh_local`: Keldysh's theorem at one eigenvalue, for every
  complete system of Jordan chains.

## References

* S. Güttel and F. Tisseur, *The nonlinear eigenvalue problem*, Acta Numerica 26 (2017), 1–94,
  Theorem 2.5 and equations (2.7)–(2.9).
-/

public section

namespace TauCeti

open Filter Function Matrix Module PowerSeries Topology

variable {𝕜 n : Type*} [NontriviallyNormedField 𝕜]

/-- The first `l` Taylor coefficients at `a` of `∑ i < l, (z - a) ^ i * x i` are the `x i`. -/
private theorem coeff_taylorSeries_sum_range (a : 𝕜) (x : ℕ → 𝕜) {l s : ℕ} (hs : s < l) :
    coeff s (taylorSeries (fun z ↦ ∑ i ∈ Finset.range l, (z - a) ^ i * x i) a) = x s := by
  have ha : AnalyticAt 𝕜 (fun z ↦ z - a) a := by fun_prop
  have h := ha.taylorSeries_eval (∑ i ∈ Finset.range l, Polynomial.monomial i (x i))
  simp only [taylorSeries_sub_const, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum,
    Polynomial.aeval_monomial, algebraMap_eq] at h
  simp [mul_comm _ (x _), h, coeff_X_pow, hs]

/-- The polar part at `a` of the product of `(z - a)⁻ˡ ∑ i < l, (z - a) ^ i * x i` with an analytic
function `g`, in terms of the `x i` and the Taylor coefficients of `g`. -/
private theorem exists_analyticAt_inv_pow_mul_eq (x : ℕ → 𝕜) (l : ℕ) {g : 𝕜 → 𝕜} {a : 𝕜}
    (hg : AnalyticAt 𝕜 g a) :
    ∃ ρ : 𝕜 → 𝕜, AnalyticAt 𝕜 ρ a ∧ ∀ z ≠ a,
      (∑ i ∈ Finset.range l, (z - a) ^ i * x i) * ((z - a) ^ l)⁻¹ * g z =
        ∑ k ∈ Finset.Icc 1 l, ((z - a) ^ k)⁻¹ *
          ∑ i ∈ Finset.range (l - k + 1), x i * coeff (l - k - i) (taylorSeries g a) + ρ z := by
  let p : 𝕜 → 𝕜 := fun z ↦ ∑ i ∈ Finset.range l, (z - a) ^ i * x i
  have hp : AnalyticAt 𝕜 p a := by fun_prop
  have hcoeff {s : ℕ} (hs : s < l) : coeff s (taylorSeries (p * g) a) =
      ∑ i ∈ Finset.range (s + 1), x i * coeff (s - i) (taylorSeries g a) := by
    rw [taylorSeries_mul hp hg, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      fun i j ↦ coeff i (taylorSeries p a) * coeff j (taylorSeries g a)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [coeff_taylorSeries_sum_range a x (by grind)]
  refine ⟨_, (hp.mul hg).iterate_dslope a l, fun z hz ↦ ?_⟩
  have hz' : z - a ≠ 0 := sub_ne_zero.mpr hz
  have htaylor := sum_add_pow_sub_smul_iterate_dslope (p * g) a z l
  simp only [← coeff_taylorSeries, smul_eq_mul, Pi.mul_apply] at htaylor
  rw [mul_right_comm, ← htaylor, add_mul, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero l hz'),
    one_mul, Finset.sum_mul]
  congr 1
  -- The Taylor coefficient of order `l - k` contributes to `(z - a)⁻ᵏ`.
  refine Finset.sum_nbij' (l - ·) (l - ·) (by grind) (by grind) (by grind) (by grind)
    fun s hs ↦ ?_
  have hs : s < l := Finset.mem_range.mp hs
  rw [Nat.sub_sub_self hs.le, ← hcoeff hs, mul_right_comm, ← div_eq_mul_inv,
    pow_sub₀ _ hz' hs.le, mul_inv, inv_inv, div_eq_inv_mul]

variable [Fintype n]

variable [DecidableEq n] {F : 𝕜 → Matrix n n 𝕜} {a : 𝕜} {d : ℕ} {l : Fin d → ℕ}
  {v : Fin d → ℕ → n → 𝕜}

/-- A factorization `F V = Φ D` near `a`, with `V` and `Φ` analytic at `a` and `D` the diagonal
matrix of the powers `(z - a) ^ exponent c`. The columns of `V` indexed by `σ j` are the
polynomials `∑ i < l j, (z - a) ^ i • v j i`; the others have exponent zero. The columns of `V a`
form the basis `b`. -/
private structure JordanFactorization (F : 𝕜 → Matrix n n 𝕜) (a : 𝕜) (l : Fin d → ℕ)
    (v : Fin d → ℕ → n → 𝕜) where
  /-- The columns that belong to the chains. -/
  σ : Fin d ↪ n
  /-- The exponents of the diagonal factor. -/
  exponent : n → ℕ
  /-- The columns of the right factor at `a`. -/
  b : Basis n 𝕜 (n → 𝕜)
  /-- The right factor. -/
  V : 𝕜 → Matrix n n 𝕜
  /-- The left factor. -/
  Φ : 𝕜 → Matrix n n 𝕜
  exponent_σ : ∀ j, exponent (σ j) = l j
  exponent_eq_zero : ∀ c ∉ Set.range σ, exponent c = 0
  b_σ : ∀ j, b (σ j) = v j 0
  col_V : ∀ c, (V a).col c = b c
  V_σ : ∀ j z r, V z r (σ j) = ∑ i ∈ Finset.range (l j), (z - a) ^ i * v j i r
  analyticAt_V : ∀ r c, AnalyticAt 𝕜 (fun z ↦ V z r c) a
  analyticAt_Φ : ∀ r c, AnalyticAt 𝕜 (fun z ↦ Φ z r c) a
  mul_eq : ∀ᶠ z in 𝓝 a, F z * V z = Φ z * diagonal fun c ↦ (z - a) ^ exponent c

omit [DecidableEq n] in
/-- If a column `V · c` of an analytic matrix function is `∑ i < k, (z - a) ^ i • u i` for a Jordan
chain `u` of length `k`, then the entries of the column `c` of `F V` vanish to order `k`. -/
private theorem IsJordanChain.le_analyticOrderAt_mul_apply {k : ℕ} {u : ℕ → n → 𝕜}
    (h : IsJordanChain F a k u) (hF : ∀ r c, AnalyticAt 𝕜 (fun z ↦ F z r c) a)
    {V : 𝕜 → Matrix n n 𝕜} {c : n}
    (hV : ∀ z r, V z r c = ∑ i ∈ Finset.range k, (z - a) ^ i * u i r) (r : n) :
    k ≤ analyticOrderAt (fun z ↦ (F z * V z) r c) a := by
  have hp (r) : AnalyticAt 𝕜 (fun z ↦ V z r c) a := by
    simp only [hV]
    fun_prop
  have hch := (isJordanChain_congr (w := fun i r ↦ coeff i (taylorSeries (fun z ↦ V z r c) a))
    fun i hi ↦ funext fun r ↦ by simp only [hV, coeff_taylorSeries_sum_range a _ hi]).mp h
  simpa only [Matrix.mul_apply, mulVec, dotProduct] using
    ((isJordanChain_coeff_taylorSeries_iff hF hp).mp hch).2.2 r

/-- A complete system of Jordan chains of an analytic function gives a factorization. -/
private theorem IsCompleteJordanSystem.nonempty_jordanFactorization
    (h : IsCompleteJordanSystem F a d l v) (hF : ∀ r c, AnalyticAt 𝕜 (fun z ↦ F z r c) a) :
    Nonempty (JordanFactorization F a l v) := by
  let e := (Basis.sumExtend h.linearIndependent).indexEquiv (Pi.basisFun 𝕜 n)
  let b := (Basis.sumExtend h.linearIndependent).reindex e
  let σ : Fin d ↪ n := Embedding.inl.trans e.toEmbedding
  have hb (j) : b (σ j) = v j 0 := by simp [b, σ, Basis.sumExtend_apply_inl]
  let m : n → ℕ := extend σ l 0
  let V (z : 𝕜) : Matrix n n 𝕜 := of fun r c ↦
    extend σ (fun j ↦ ∑ i ∈ Finset.range (l j), (z - a) ^ i * v j i r) (fun c ↦ b c r) c
  have hmσ (j) : m (σ j) = l j := σ.injective.extend_apply ..
  have hm0 (c) (hc : c ∉ Set.range σ) : m c = 0 := extend_apply' _ _ _ hc
  have hVσ (j z r) : V z r (σ j) = ∑ i ∈ Finset.range (l j), (z - a) ^ i * v j i r :=
    (of_apply ..).trans (σ.injective.extend_apply ..)
  have hV0 (c z r) (hc : c ∉ Set.range σ) : V z r c = b c r :=
    (of_apply ..).trans (extend_apply' _ _ _ hc)
  have hV (r c) : AnalyticAt 𝕜 (fun z ↦ V z r c) a := by
    by_cases hc : c ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hc
      simp only [hVσ]
      fun_prop
    · simpa only [hV0 _ _ _ hc] using analyticAt_const
  have hord (r c) : m c ≤ analyticOrderAt (fun z ↦ (F z * V z) r c) a := by
    by_cases hc : c ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hc
      exact hmσ j ▸ (h.chain j).le_analyticOrderAt_mul_apply hF (hVσ j) r
    · simp [hm0 c hc]
  choose Φ hΦ hFV using fun r c ↦
    (natCast_le_analyticOrderAt (AnalyticAt.matrix_mul_apply hF hV r c)).mp (hord r c)
  refine ⟨σ, m, b, V, fun z ↦ of fun r c ↦ Φ r c z, hmσ, hm0, hb, fun c ↦ ?_, hVσ, hV, hΦ, ?_⟩
  · ext r
    by_cases hc : c ∈ Set.range σ
    · obtain ⟨j, rfl⟩ := hc
      rw [col_apply, hVσ, hb,
        Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (h.chain j).pos) (by simp_all)]
      simp
    · exact hV0 c a r hc
  · filter_upwards [eventually_all.mpr fun r ↦ eventually_all.mpr (hFV r)] with z hz
    ext r c
    rw [hz, mul_diagonal, of_apply, smul_eq_mul, mul_comm]

namespace JordanFactorization

/-- The right factor is invertible at `a`. -/
private theorem det_V_ne_zero (J : JordanFactorization F a l v) : (J.V a).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit,
    funext J.col_V]
  exact J.b.linearIndependent

/-- Near `a` the function is `Φ D V⁻¹`. -/
private theorem eventually_eq (J : JordanFactorization F a l v) :
    ∀ᶠ z in 𝓝 a, F z = J.Φ z * (diagonal fun c ↦ (z - a) ^ J.exponent c) * (J.V z)⁻¹ := by
  filter_upwards [J.mul_eq, (AnalyticAt.matrix_det J.analyticAt_V).continuousAt.eventually_ne
    J.det_V_ne_zero] with z hz hzV
  rw [← hz, mul_nonsing_inv_cancel_right _ _ hzV.isUnit]

/-- A function with such a factorization has analytic entries. -/
private theorem analyticAt (J : JordanFactorization F a l v) (r c : n) :
    AnalyticAt 𝕜 (fun z ↦ F z r c) a := by
  have hD (r c : n) :
      AnalyticAt 𝕜 (fun z ↦ (diagonal fun c ↦ (z - a) ^ J.exponent c) r c) a := by
    simp only [diagonal_apply]
    split_ifs <;> fun_prop
  refine (AnalyticAt.matrix_mul_apply (AnalyticAt.matrix_mul_apply J.analyticAt_Φ hD)
    (AnalyticAt.matrix_inv_apply J.analyticAt_V J.det_V_ne_zero) r c).congr ?_
  filter_upwards [J.eventually_eq] with z hz
  rw [← hz]

/-- The prescribed lengths are positive. -/
private theorem length_pos (J : JordanFactorization F a l v) (j : Fin d) : 0 < l j := by
  refine Nat.pos_of_ne_zero fun hj ↦ J.b.ne_zero (J.σ j) (funext fun r ↦ ?_)
  rw [← J.col_V, col_apply, J.V_σ, hj, Finset.sum_range_zero, Pi.zero_apply]

/-- The coordinates of `V a y` in the basis `b` are the entries of `y`. -/
private theorem coord_mulVec (J : JordanFactorization F a l v) (y : n → 𝕜) (c : n) :
    J.b.coord c (J.V a *ᵥ y) = y c := by
  have : J.V a *ᵥ y = ∑ i, y i • J.b i := by
    ext r
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, ← J.col_V, col_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [this, J.b.coord_apply, J.b.repr_sum_self]

/-- The coordinate of index `c` vanishes on the span of heads with other indices. -/
private theorem coord_eq_zero (J : JordanFactorization F a l v) {ι : Type*} {f : ι → Fin d} {c : n}
    (hc : ∀ i, J.σ (f i) ≠ c) {x : n → 𝕜}
    (hx : x ∈ Submodule.span 𝕜 (Set.range fun i ↦ v (f i) 0)) :
    J.b.coord c x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (J.b.coord c))).mpr ?_ hx
  rintro _ ⟨i, rfl⟩
  simp [← J.b_σ, Finsupp.single_eq_of_ne (hc i).symm]

/-- A nonzero vector in the kernel of `Φ a` has a nonzero coordinate that belongs to a chain. -/
private theorem exists_apply_σ_ne_zero (J : JordanFactorization F a l v)
    (h : IsCompleteJordanSystem F a d l v) {γ : n → 𝕜} (hγ0 : γ ≠ 0) (hγ : J.Φ a *ᵥ γ = 0) :
    ∃ j, γ (J.σ j) ≠ 0 := by
  by_contra! hall
  have hD : (diagonal fun c ↦ (a - a) ^ J.exponent c) *ᵥ γ = γ := by
    ext c
    by_cases hc : c ∈ Set.range J.σ
    · obtain ⟨j, rfl⟩ := hc
      rw [mulVec_diagonal, hall, mul_zero]
    · rw [mulVec_diagonal, J.exponent_eq_zero c hc, pow_zero, one_mul]
  have hker : J.V a *ᵥ γ ∈ Submodule.span 𝕜 (Set.range fun j ↦ v j 0) := by
    rw [h.span_eq, LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, J.mul_eq.self_of_nhds,
      ← mulVec_mulVec, hD, hγ]
  refine hγ0 (funext fun c ↦ ?_)
  by_cases hc : c ∈ Set.range J.σ
  · obtain ⟨j, rfl⟩ := hc
    exact hall j
  · rw [← J.coord_mulVec γ c]
    exact J.coord_eq_zero (fun i hi ↦ hc ⟨i, hi⟩) hker

/-- The left factor is invertible at `a`, because the chains have maximal lengths. -/
private theorem det_Φ_ne_zero (J : JordanFactorization F a l v)
    (h : IsCompleteJordanSystem F a d l v) : (J.Φ a).det ≠ 0 := by
  intro hdet
  obtain ⟨γ, hγ0, hγ⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  -- Let `j` be the first chain with `γ (σ j) ≠ 0`; then all exponents with `γ c ≠ 0` are `≤ l j`.
  obtain ⟨j, hj, hmin⟩ := WellFounded.has_min wellFounded_lt {j | γ (J.σ j) ≠ 0}
    (J.exists_apply_σ_ne_zero h hγ0 hγ)
  have hle (c) (hc : γ c ≠ 0) : J.exponent c ≤ l j := by
    by_cases hcσ : c ∈ Set.range J.σ
    · obtain ⟨i, rfl⟩ := hcσ
      exact J.exponent_σ i ▸ h.antitone (not_lt.mp (hmin i hc))
    · simp [J.exponent_eq_zero c hcσ]
  -- The function `V y` starts a chain that is longer than the maximal length `l j`.
  let y (z : 𝕜) (c : n) : 𝕜 := (z - a) ^ (l j - J.exponent c) * γ c
  have hVy := AnalyticAt.matrix_mulVec_apply J.analyticAt_V
    (v := y) (fun c ↦ by fun_prop : ∀ c, AnalyticAt 𝕜 (fun z ↦ y z c) a)
  have hyj : J.b.coord (J.σ j) (J.V a *ᵥ y a) ≠ 0 := by
    simpa [J.coord_mulVec, y, J.exponent_σ] using hj
  have hΦγ := AnalyticAt.matrix_mulVec_apply (v := fun _ ↦ γ) J.analyticAt_Φ
    fun _ ↦ analyticAt_const
  have hord (r) : (l j + 1 : ℕ) ≤ analyticOrderAt (fun z ↦ (F z *ᵥ (J.V z *ᵥ y z)) r) a := by
    have heq : (fun z ↦ (F z *ᵥ (J.V z *ᵥ y z)) r) =ᶠ[𝓝 a]
        ((· - a) ^ l j) * fun z ↦ (J.Φ z *ᵥ γ) r := by
      filter_upwards [J.mul_eq] with z hz
      have hDy : (diagonal fun c ↦ (z - a) ^ J.exponent c) *ᵥ y z = (z - a) ^ l j • γ := by
        ext c
        by_cases hc : γ c = 0
        · simp [y, mulVec_diagonal, hc]
        · rw [mulVec_diagonal, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hle c hc),
            Pi.smul_apply, smul_eq_mul]
      rw [mulVec_mulVec, hz, ← mulVec_mulVec, hDy, mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply]
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul (by fun_prop) (hΦγ r),
      analyticOrderAt_centeredMonomial, Nat.cast_succ]
    gcongr
    exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr <|
      (hΦγ r).analyticOrderAt_ne_zero.mpr (congrFun hγ r))
  have hchain := (isJordanChain_coeff_taylorSeries_iff J.analyticAt hVy).mpr
    ⟨Nat.succ_pos (l j), fun h0 ↦ hyj (by rw [h0, map_zero]), hord⟩
  refine (Nat.lt_succ_self (l j)).not_ge (h.maximal j _ _ hchain fun hmem ↦ hyj ?_)
  simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries] at hmem
  exact J.coord_eq_zero (fun i ↦ J.σ.injective.ne i.property.ne) hmem

/-- The conjugated Taylor coefficients of the rows of `Φ⁻¹` that belong to the chains are left
Jordan chains. -/
private theorem isLeftJordanChain [StarAddMonoid 𝕜] (J : JordanFactorization F a l v)
    (hdet : (J.Φ a).det ≠ 0) (j : Fin d) :
    IsLeftJordanChain F a (l j)
      fun i c ↦ star (coeff i (taylorSeries (fun z ↦ (J.Φ z)⁻¹ (J.σ j) c) a)) := by
  have hΦ := AnalyticAt.matrix_inv_apply J.analyticAt_Φ hdet
  simp only [isLeftJordanChain_iff, Pi.star_def, star_star]
  refine (isJordanChain_coeff_taylorSeries_iff (fun r c ↦ J.analyticAt c r) (hΦ (J.σ j))).mpr
    ⟨J.length_pos j, fun h0 ↦ hdet ?_, fun r ↦ ?_⟩
  · have hinv : (J.Φ a)⁻¹.det = 0 := det_eq_zero_of_row_eq_zero (J.σ j) (congrFun h0)
    simpa [det_nonsing_inv] using hinv
  · refine (natCast_le_analyticOrderAt <| AnalyticAt.matrix_mulVec_apply
      (M := fun z ↦ (F z)ᵀ) (fun r c ↦ J.analyticAt c r) (hΦ (J.σ j)) r).mpr
      ⟨_, AnalyticAt.matrix_inv_apply J.analyticAt_V J.det_V_ne_zero (J.σ j) r, ?_⟩
    filter_upwards [J.eventually_eq,
      (AnalyticAt.matrix_det J.analyticAt_Φ).continuousAt.eventually_ne hdet] with z hz hzΦ
    have hmul : (J.Φ z)⁻¹ * F z = (diagonal fun c ↦ (z - a) ^ J.exponent c) * (J.V z)⁻¹ := by
      rw [hz, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hzΦ.isUnit]
    have hrow := congrFun (congrFun hmul (J.σ j)) r
    rw [diagonal_mul, J.exponent_σ, Matrix.mul_apply] at hrow
    simpa only [mulVec_transpose, vecMul, dotProduct, smul_eq_mul] using hrow

/-- Off `a`, the inverse of `F` is `V D⁻¹ Φ⁻¹`. In each entry the columns that belong to no chain
contribute an analytic function. -/
private theorem eventually_inv_apply_eq (J : JordanFactorization F a l v) :
    ∀ᶠ z in 𝓝[≠] a, ∀ r c, (F z)⁻¹ r c =
      ∑ j, (∑ i ∈ Finset.range (l j), (z - a) ^ i * v j i r) * ((z - a) ^ l j)⁻¹ *
        (J.Φ z)⁻¹ (J.σ j) c + ∑ i ∈ (Finset.univ.map J.σ)ᶜ, J.V z r i * (J.Φ z)⁻¹ i c := by
  filter_upwards [J.eventually_eq.filter_mono nhdsWithin_le_nhds,
    ((AnalyticAt.matrix_det J.analyticAt_V).continuousAt.eventually_ne
      J.det_V_ne_zero).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzV hza r c
  have hD : (diagonal fun c ↦ (z - a) ^ J.exponent c)⁻¹ =
      diagonal fun c ↦ ((z - a) ^ J.exponent c)⁻¹ :=
    inv_eq_right_inv (by simp [mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hza))])
  rw [hz, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hzV.isUnit, hD,
    ← Matrix.mul_assoc, Matrix.mul_apply,
    ← Finset.sum_add_sum_compl (Finset.univ.map J.σ), Finset.sum_map]
  congr 1
  · simp only [mul_diagonal, J.exponent_σ, J.V_σ]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_diagonal, J.exponent_eq_zero i (by simpa using hi), pow_zero, inv_one, mul_one]

end JordanFactorization

/-- An analytic matrix function that has a complete system of Jordan chains at `a` is invertible at
all points `z ≠ a` near `a`. -/
theorem IsCompleteJordanSystem.eventually_det_ne_zero (h : IsCompleteJordanSystem F a d l v)
    (hF : ∀ r c, AnalyticAt 𝕜 (fun z ↦ F z r c) a) : ∀ᶠ z in 𝓝[≠] a, (F z).det ≠ 0 := by
  obtain ⟨J⟩ := h.nonempty_jordanFactorization hF
  filter_upwards [J.mul_eq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    ((AnalyticAt.matrix_det J.analyticAt_Φ).continuousAt.eventually_ne
      (J.det_Φ_ne_zero h)).filter_mono nhdsWithin_le_nhds] with z hz hza hzΦ
  refine left_ne_zero_of_mul (b := (J.V z).det) ?_
  rw [← det_mul, hz, det_mul, det_diagonal]
  exact mul_ne_zero hzΦ
    (Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero _ (sub_ne_zero.mpr hza))

/-- **Keldysh's theorem at one eigenvalue.** Let the entries of `F` be analytic at `a`, and let `v`
be a complete system of Jordan chains of `F` at `a`, of lengths `l`. Then there are left Jordan
chains `w` of the same lengths such that `F(z)⁻¹` minus the principal part
`∑ j, ∑ k ∈ [1, l j], (z - a)⁻ᵏ ∑ i ≤ l j - k, v j i (w j (l j - k - i))ᴴ` agrees near `a`, off `a`,
with a function analytic at `a`. If `F a` is invertible, then the system is empty and there is no
principal part. -/
theorem IsCompleteJordanSystem.keldysh_local [StarAddMonoid 𝕜]
    (h : IsCompleteJordanSystem F a d l v) (hF : ∀ r c, AnalyticAt 𝕜 (fun z ↦ F z r c) a) :
    ∃ w : Fin d → ℕ → n → 𝕜, (∀ j, IsLeftJordanChain F a (l j) (w j)) ∧
      ∃ R : 𝕜 → Matrix n n 𝕜, (∀ r c, AnalyticAt 𝕜 (fun z ↦ R z r c) a) ∧
        ∀ᶠ z in 𝓝[≠] a, (F z)⁻¹ =
          ∑ j, ∑ k ∈ Finset.Icc 1 (l j), ((z - a) ^ k)⁻¹ •
            ∑ i ∈ Finset.range (l j - k + 1), vecMulVec (v j i) (star (w j (l j - k - i))) +
          R z := by
  obtain ⟨J⟩ := h.nonempty_jordanFactorization hF
  have hdet := J.det_Φ_ne_zero h
  have hΦ := AnalyticAt.matrix_inv_apply J.analyticAt_Φ hdet
  choose ρ hρ hρz using fun j r c ↦
    exists_analyticAt_inv_pow_mul_eq (fun i ↦ v j i r) (l j) (hΦ (J.σ j) c)
  refine ⟨_, J.isLeftJordanChain hdet, fun z ↦ of fun r c ↦
    ∑ j, ρ j r c z + ∑ i ∈ (Finset.univ.map J.σ)ᶜ, J.V z r i * (J.Φ z)⁻¹ i c, fun r c ↦ ?_, ?_⟩
  · simp only [of_apply]
    exact (Finset.analyticAt_fun_sum _ fun j _ ↦ hρ j r c).add
      (Finset.analyticAt_fun_sum _ fun i _ ↦ (J.analyticAt_V r i).mul (hΦ i c))
  · filter_upwards [J.eventually_inv_apply_eq, self_mem_nhdsWithin] with z hz hza
    ext r c
    simp only [hz, hρz _ _ _ z hza, Finset.sum_add_distrib, add_assoc, Matrix.add_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, star_star,
      of_apply]

end TauCeti
