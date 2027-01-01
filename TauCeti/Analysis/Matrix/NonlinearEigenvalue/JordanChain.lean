/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.Analysis.Matrix.Determinant.TaylorSeries
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# Jordan chains of analytic matrix functions

A nonlinear eigenvalue problem asks for a nonzero vector in the kernel of a matrix
`F a`. A Jordan chain continues this vector to a formal solution to finite order.
We use Taylor series directly, so the equations also work in positive characteristic.
Over a complete field of characteristic zero, the coefficients of analytic entries
are the normalized derivatives (`TauCeti.taylorCoeff_apply_eq_iteratedDeriv_div`).
Complete systems choose independent heads with successively maximal chain lengths.
These partial multiplicities control the principal part of the inverse at an eigenvalue.

* `TauCeti.isJordanChain_congr` and `TauCeti.IsJordanChain.truncate` allow replacing the
  unused tail and shortening a chain, with analogous results for left chains.
* `TauCeti.isJordanChain_coeff_taylorSeries_iff` describes chains by analytic vector functions
  `x` for which `F x` vanishes to high order.
* `TauCeti.isCompleteJordanSystem_congr` allows replacing all unused tails.
* `TauCeti.IsCompleteJordanSystem.antitone` orders the partial multiplicities, which are
  intrinsic by `TauCeti.IsCompleteJordanSystem.length_unique`.
* `TauCeti.isLeftJordanChain_iff` reduces left chains to right chains of the transpose.
* `TauCeti.isLeftJordanChain_one_iff` characterizes length-one chains by the left kernel.
* `TauCeti.IsJordanChain.le_analyticOrderAt_det` bounds a chain's length by the order
  of the determinant, with the same bound for left chains by transposition.
* `TauCeti.exists_isCompleteJordanSystem` gives a complete system whenever the determinant
  has finite order, including the empty system at regular points.

See Güttel and Tisseur, *The nonlinear eigenvalue problem* (2017), Definition 2.3
and Theorem 2.1.
-/

public noncomputable section

namespace TauCeti

open Filter Matrix PowerSeries Topology
open scoped PowerSeries

variable {𝕜 n m : Type*} [NontriviallyNormedField 𝕜]

variable [Fintype n]

/-- A right Jordan chain of length `k` has nonzero head and solves the coefficient
equations through degree `k - 1`. The tail of `v` starting at `k` is ignored. -/
structure IsJordanChain (F : 𝕜 → Matrix m n 𝕜) (a : 𝕜) (k : ℕ) (v : ℕ → n → 𝕜) : Prop where
  pos : 0 < k
  head_ne_zero : v 0 ≠ 0
  coeff_eq_zero : ∀ i < k, ∑ j ∈ Finset.range (i + 1), taylorCoeff F a j *ᵥ v (i - j) = 0

variable {F : 𝕜 → Matrix m n 𝕜} {a : 𝕜} {k : ℕ} {v : ℕ → n → 𝕜}

/-- Replacing the unused tail preserves a right chain. -/
theorem isJordanChain_congr {w : ℕ → n → 𝕜} (he : ∀ i < k, v i = w i) :
    IsJordanChain F a k v ↔ IsJordanChain F a k w := by
  have transfer {x y : ℕ → n → 𝕜} (e : ∀ i < k, x i = y i) (h : IsJordanChain F a k x) :
      IsJordanChain F a k y := by
    refine ⟨h.pos, e 0 h.pos ▸ h.head_ne_zero, fun i hi ↦ ?_⟩
    rw [← h.coeff_eq_zero i hi]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [e _ (lt_of_le_of_lt (Nat.sub_le i j) hi)]
  exact ⟨transfer he, transfer fun i hi ↦ (he i hi).symm⟩

/-- Any nonempty prefix of a right chain is a right chain. -/
theorem IsJordanChain.truncate (h : IsJordanChain F a k v) {j : ℕ} (hj : 0 < j) (hle : j ≤ k) :
    IsJordanChain F a j v :=
  ⟨hj, h.head_ne_zero, fun i hi ↦ h.coeff_eq_zero i (hi.trans_le hle)⟩

/-- A chain starts with a null vector. -/
theorem IsJordanChain.head_mem_ker (h : IsJordanChain F a k v) :
    v 0 ∈ LinearMap.ker (F a).mulVecLin := by
  simpa [LinearMap.mem_ker] using h.coeff_eq_zero 0 h.pos

/-- Every nonzero null vector starts a chain of length one. -/
@[simp]
theorem isJordanChain_one_iff :
    IsJordanChain F a 1 v ↔ v 0 ≠ 0 ∧ (F a) *ᵥ v 0 = 0 := by
  constructor
  · exact fun h ↦ ⟨h.head_ne_zero, by simpa [LinearMap.mem_ker] using h.head_mem_ker⟩
  · rintro ⟨hv, h⟩
    refine ⟨by decide, hv, fun i hi ↦ ?_⟩
    have : i = 0 := by omega
    subst i
    simpa using h

/-- A left Jordan chain satisfies the coefficient equations with conjugate row
vectors on the left. -/
structure IsLeftJordanChain [StarAddMonoid 𝕜] (F : 𝕜 → Matrix n m 𝕜) (a : 𝕜) (k : ℕ)
    (w : ℕ → n → 𝕜) : Prop where
  pos : 0 < k
  head_ne_zero : w 0 ≠ 0
  coeff_eq_zero : ∀ i < k, ∑ j ∈ Finset.range (i + 1), star (w (i - j)) ᵥ* taylorCoeff F a j = 0

/-- Transpose the matrix function and conjugate the vectors to turn left chains into
right chains without conjugating the analytic variable. -/
theorem isLeftJordanChain_iff [StarAddMonoid 𝕜] {G : 𝕜 → Matrix n m 𝕜} :
    IsLeftJordanChain G a k v ↔
      IsJordanChain (fun z ↦ (G z)ᵀ) a k (fun i ↦ star (v i)) := by
  constructor <;> intro h <;>
    exact ⟨h.pos, by simpa using h.head_ne_zero, by
      simpa only [taylorCoeff_transpose, mulVec_transpose] using h.coeff_eq_zero⟩

/-- The conjugate of a left chain's head lies in the left kernel. -/
theorem IsLeftJordanChain.head_mem_ker [StarAddMonoid 𝕜] {G : 𝕜 → Matrix n m 𝕜}
    (h : IsLeftJordanChain G a k v) : star (v 0) ∈ LinearMap.ker (G a).vecMulLinear := by
  simpa [LinearMap.mem_ker, mulVec_transpose] using (isLeftJordanChain_iff.mp h).head_mem_ker

/-- A left chain of length one is determined by its nonzero head and the left kernel equation. -/
@[simp]
theorem isLeftJordanChain_one_iff [StarAddMonoid 𝕜] {G : 𝕜 → Matrix n m 𝕜} :
    IsLeftJordanChain G a 1 v ↔ v 0 ≠ 0 ∧ star (v 0) ᵥ* G a = 0 := by
  rw [isLeftJordanChain_iff, isJordanChain_one_iff]
  simp [mulVec_transpose]

/-- Replacing the unused tail preserves a left chain. -/
theorem isLeftJordanChain_congr [StarAddMonoid 𝕜] {G : 𝕜 → Matrix n m 𝕜} {w : ℕ → n → 𝕜}
    (he : ∀ i < k, v i = w i) : IsLeftJordanChain G a k v ↔ IsLeftJordanChain G a k w := by
  rw [isLeftJordanChain_iff, isLeftJordanChain_iff]
  exact isJordanChain_congr fun i hi ↦ congrArg star (he i hi)

/-- Any nonempty prefix of a left chain is a left chain. -/
theorem IsLeftJordanChain.truncate [StarAddMonoid 𝕜] {G : 𝕜 → Matrix n m 𝕜}
    (h : IsLeftJordanChain G a k v) {j : ℕ} (hj : 0 < j) (hle : j ≤ k) :
    IsLeftJordanChain G a j v :=
  isLeftJordanChain_iff.mpr ((isLeftJordanChain_iff.mp h).truncate hj hle)

section Order

/-- The coefficient equations for a chain are exactly divisibility of the formal
matrix-vector product by `X ^ k` in every coordinate. -/
theorem isJordanChain_iff_dvd_mulVec :
    IsJordanChain F a k v ↔ 0 < k ∧ v 0 ≠ 0 ∧
      ∀ r, X ^ k ∣ (taylorMatrix F a *ᵥ
        (fun c ↦ PowerSeries.mk fun i ↦ v i c)) r := by
  have he (r : m) (i : ℕ) :
      coeff i ((taylorMatrix F a *ᵥ
        (fun c ↦ PowerSeries.mk fun j ↦ v j c)) r) =
        (∑ j ∈ Finset.range (i + 1), taylorCoeff F a j *ᵥ v (i - j)) r := by
    simp only [mulVec, dotProduct, taylorMatrix_apply, map_sum, coeff_mul, Finset.sum_apply]
    rw [Finset.sum_comm (s := Finset.range (i + 1))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l ↦ coeff j (taylorSeries (fun z ↦ F z r c) a) *
        coeff l (PowerSeries.mk fun t ↦ v t c))]
    simp only [coeff_mk, taylorCoeff_apply]
  simp only [X_pow_dvd_iff, he]
  exact ⟨fun h ↦ ⟨h.pos, h.head_ne_zero, fun r i hi ↦ congrFun (h.coeff_eq_zero i hi) r⟩,
    fun ⟨hk, hv, h⟩ ↦ ⟨hk, hv, fun i hi ↦ funext fun r ↦ h r i hi⟩⟩

/-- The Taylor coefficients at `a` of an analytic vector function `x` form a Jordan chain of
length `k` for `F` exactly when `k` is positive, `x a` is nonzero and `F x` vanishes to order at
least `k` at `a`. -/
theorem isJordanChain_coeff_taylorSeries_iff
    (hF : ∀ r c, AnalyticAt 𝕜 (fun z ↦ F z r c) a) {x : 𝕜 → n → 𝕜}
    (hx : ∀ c, AnalyticAt 𝕜 (fun z ↦ x z c) a) :
    IsJordanChain F a k (fun i c ↦ coeff i (taylorSeries (fun z ↦ x z c) a)) ↔
      0 < k ∧ x a ≠ 0 ∧ ∀ r, k ≤ analyticOrderAt (fun z ↦ (F z *ᵥ x z) r) a := by
  have hmk (c : n) : (PowerSeries.mk fun i ↦ coeff i (taylorSeries (fun z ↦ x z c) a)) =
      taylorSeries (fun z ↦ x z c) a := by
    ext i
    rw [coeff_mk]
  simp only [isJordanChain_iff_dvd_mulVec, hmk, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_taylorSeries, ← taylorSeries_mulVec (hF _) hx,
    (AnalyticAt.matrix_mulVec_apply hF hx _).X_pow_dvd_taylorSeries_iff]

/-- The conjugated Taylor coefficients of an analytic row `x` form a left chain of length
`k` exactly when `k` is positive, `x a` is nonzero and `x G` vanishes to order at least `k`. -/
theorem isLeftJordanChain_coeff_taylorSeries_iff [StarAddMonoid 𝕜] {G : 𝕜 → Matrix n m 𝕜}
    (hG : ∀ r c, AnalyticAt 𝕜 (fun z ↦ G z r c) a) {x : 𝕜 → n → 𝕜}
    (hx : ∀ r, AnalyticAt 𝕜 (fun z ↦ x z r) a) :
    IsLeftJordanChain G a k (fun i r ↦ star (coeff i (taylorSeries (fun z ↦ x z r) a))) ↔
      0 < k ∧ x a ≠ 0 ∧ ∀ c, k ≤ analyticOrderAt (fun z ↦ (x z ᵥ* G z) c) a := by
  simpa only [isLeftJordanChain_iff, Pi.star_def, star_star, mulVec_transpose] using
    (isJordanChain_coeff_taylorSeries_iff (F := fun z ↦ (G z)ᵀ) (k := k) (fun r c ↦ hG c r) hx)

/-- If column `c` of `V` agrees near `a` with `∑ i < k, (z - a) ^ i • u i` for a Jordan
chain `u` of length `k`, then the entries of column `c` of `F V` vanish to order at least `k`. -/
theorem IsJordanChain.le_analyticOrderAt_mul_apply {u : ℕ → n → 𝕜}
    (h : IsJordanChain F a k u) (hF : ∀ r c, AnalyticAt 𝕜 (fun z ↦ F z r c) a)
    {ι : Type*} {V : 𝕜 → Matrix n ι 𝕜} {c : ι}
    (hV : ∀ᶠ z in 𝓝 a, ∀ r, V z r c = ∑ i ∈ Finset.range k, (z - a) ^ i * u i r) (r : m) :
    k ≤ analyticOrderAt (fun z ↦ (F z * V z) r c) a := by
  have heq (r) : (fun z ↦ V z r c) =ᶠ[𝓝 a] fun z ↦ ∑ i ∈ Finset.range k, (z - a) ^ i * u i r :=
    hV.mono fun _ hz ↦ hz r
  have hp (r) : AnalyticAt 𝕜 (fun z ↦ V z r c) a := by
    refine AnalyticAt.congr ?_ (heq r).symm
    fun_prop
  have hch := (isJordanChain_congr (w := fun i r ↦ coeff i (taylorSeries (fun z ↦ V z r c) a))
    fun i hi ↦ funext fun r ↦ by
      rw [taylorSeries_congr (heq r), coeff_taylorSeries_sum_range a _ hi]).mp h
  simpa only [Matrix.mul_apply, mulVec, dotProduct] using
    ((isJordanChain_coeff_taylorSeries_iff hF hp).mp hch).2.2 r

/-- If row `c` of `W` agrees near `a` with the polynomial whose coefficients are the conjugates
of a left Jordan chain `u` of length `k`, then the entries of row `c` of `W G` vanish to order at
least `k` at `a`. -/
theorem IsLeftJordanChain.le_analyticOrderAt_mul_apply [StarAddMonoid 𝕜]
    {G : 𝕜 → Matrix n m 𝕜} {u : ℕ → n → 𝕜}
    (h : IsLeftJordanChain G a k u) (hG : ∀ r c, AnalyticAt 𝕜 (fun z ↦ G z r c) a)
    {ι : Type*} {W : 𝕜 → Matrix ι n 𝕜} {c : ι}
    (hW : ∀ᶠ z in 𝓝 a, ∀ r, W z c r = ∑ i ∈ Finset.range k, (z - a) ^ i * star (u i r))
    (r : m) :
    k ≤ analyticOrderAt (fun z ↦ (W z * G z) c r) a := by
  simpa only [← transpose_mul, transpose_apply] using
    (isLeftJordanChain_iff.mp h).le_analyticOrderAt_mul_apply
      (V := fun z ↦ (W z)ᵀ) (c := c) (fun i j ↦ hG j i) hW r

variable [DecidableEq n] {A : 𝕜 → Matrix n n 𝕜}

/-- A Jordan chain cannot be longer than the order of vanishing of the determinant. -/
theorem IsJordanChain.le_analyticOrderAt_det (h : IsJordanChain A a k v)
    (hA : ∀ r c, AnalyticAt 𝕜 (fun z ↦ A z r c) a) :
    k ≤ analyticOrderAt (fun z ↦ (A z).det) a := by
  let M := taylorMatrix A a
  let u := fun c ↦ PowerSeries.mk fun i ↦ v i c
  obtain ⟨r, hr⟩ := Function.ne_iff.mp h.head_ne_zero
  have hu : IsUnit (u r) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mk, isUnit_iff_ne_zero]
    exact hr
  have hd : ∀ i, X ^ k ∣ (M *ᵥ u) i := (isJordanChain_iff_dvd_mulVec.mp h).2.2
  have hdet := Matrix.dvd_mulVec_apply hd M.adjugate r
  rw [mulVec_mulVec, adjugate_mul] at hdet
  simp only [smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
    hu.dvd_mul_right] at hdet
  rw [← (AnalyticAt.matrix_det hA).X_pow_dvd_taylorSeries_iff, taylorSeries_det hA]
  exact hdet

/-- A left Jordan chain also has length bounded by the order of the determinant. -/
theorem IsLeftJordanChain.le_analyticOrderAt_det [StarAddMonoid 𝕜]
    (h : IsLeftJordanChain A a k v) (hA : ∀ r c, AnalyticAt 𝕜 (fun z ↦ A z r c) a) :
    k ≤ analyticOrderAt (fun z ↦ (A z).det) a := by
  simpa only [det_transpose] using
    (isLeftJordanChain_iff.mp h).le_analyticOrderAt_det (fun r c ↦ hA c r)

end Order

open Submodule Module

/-- A complete system of right chains. Their heads form a basis of the kernel.
At each step the length is maximal among chains whose heads are outside the
span of the preceding heads. The lengths are the partial multiplicities. -/
structure IsCompleteJordanSystem (F : 𝕜 → Matrix m n 𝕜) (a : 𝕜) (d : ℕ)
    (l : Fin d → ℕ) (u : Fin d → ℕ → n → 𝕜) : Prop where
  chain : ∀ j, IsJordanChain F a (l j) (u j)
  linearIndependent : LinearIndependent 𝕜 fun j ↦ u j 0
  span_eq : span 𝕜 (Set.range fun j ↦ u j 0) = LinearMap.ker (F a).mulVecLin
  maximal : ∀ j k (v : ℕ → n → 𝕜), IsJordanChain F a k v →
    v 0 ∉ span 𝕜 (Set.range fun i : {i : Fin d // i < j} ↦ u i 0) → k ≤ l j

/-- Replacing the unused tails preserves a complete system. -/
theorem isCompleteJordanSystem_congr {d : ℕ} {l : Fin d → ℕ} {u w : Fin d → ℕ → n → 𝕜}
    (he : ∀ j, ∀ i < l j, u j i = w j i) :
    IsCompleteJordanSystem F a d l u ↔ IsCompleteJordanSystem F a d l w := by
  have transfer {x y : Fin d → ℕ → n → 𝕜} (e : ∀ j, ∀ i < l j, x j i = y j i)
      (h : IsCompleteJordanSystem F a d l x) : IsCompleteJordanSystem F a d l y := by
    have heads (j) : y j 0 = x j 0 := (e j 0 (h.chain j).pos).symm
    exact ⟨fun j ↦ (isJordanChain_congr (e j)).mp (h.chain j),
      by simpa only [heads] using h.linearIndependent,
      by simpa only [heads] using h.span_eq, by simpa only [heads] using h.maximal⟩
  exact ⟨transfer he, transfer fun j i hi ↦ (he j i hi).symm⟩

/-- The partial multiplicities are nonincreasing. -/
theorem IsCompleteJordanSystem.antitone {d : ℕ} {l : Fin d → ℕ}
    {u : Fin d → ℕ → n → 𝕜} (h : IsCompleteJordanSystem F a d l u) : Antitone l := by
  intro i j hij
  refine h.maximal i _ _ (h.chain j) fun hj ↦ h.linearIndependent.notMem_span j (span_mono ?_ hj)
  rintro _ ⟨t, rfl⟩
  exact ⟨t.val, (t.property.trans_le hij).ne, rfl⟩

/-- The partial multiplicities are independent of the choice of complete system. -/
theorem IsCompleteJordanSystem.length_unique {d : ℕ} {l l' : Fin d → ℕ}
    {u w : Fin d → ℕ → n → 𝕜} (h : IsCompleteJordanSystem F a d l u)
    (h' : IsCompleteJordanSystem F a d l' w) : l = l' := by
  funext j
  have bound {b c : Fin d → ℕ} {x y : Fin d → ℕ → n → 𝕜}
      (hx : IsCompleteJordanSystem F a d b x) (hy : IsCompleteJordanSystem F a d c y) :
      b j ≤ c j := by
    by_contra! hlt
    -- All the first j + 1 heads would lie in the span of just j heads.
    have hs : span 𝕜 (Set.range fun i : {i : Fin d // i ≤ j} ↦ x i 0) ≤
        span 𝕜 (Set.range fun i : {i : Fin d // i < j} ↦ y i 0) := by
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_contra hn
      exact (hlt.trans_le (hx.antitone i.property)).not_ge (hy.maximal j _ _ (hx.chain i) hn)
    have hd := Submodule.finrank_mono hs
    have ix : LinearIndependent 𝕜 (fun i : {i : Fin d // i ≤ j} ↦ x i 0) :=
      hx.linearIndependent.comp _ Subtype.val_injective
    have iy : LinearIndependent 𝕜 (fun i : {i : Fin d // i < j} ↦ y i 0) :=
      hy.linearIndependent.comp _ Subtype.val_injective
    rw [finrank_span_eq_card ix, finrank_span_eq_card iy] at hd
    let f : {i : Fin d // i < j} → {i : Fin d // i ≤ j} := fun i ↦ ⟨i, i.property.le⟩
    refine (Fintype.card_lt_of_injective_not_surjective f
      (fun _ _ he ↦ Subtype.ext (Subtype.mk.inj he)) ?_).not_ge hd
    intro hf
    obtain ⟨i, hi⟩ := hf ⟨j, le_rfl⟩
    exact i.property.ne (congrArg Subtype.val hi)
  exact le_antisymm (bound h h') (bound h' h)

/-- The number of chains in a complete system is the geometric multiplicity. -/
theorem IsCompleteJordanSystem.finrank_ker {d : ℕ} {l : Fin d → ℕ}
    {u : Fin d → ℕ → n → 𝕜} (h : IsCompleteJordanSystem F a d l u) :
    finrank 𝕜 (LinearMap.ker (F a).mulVecLin) = d := by
  rw [← h.span_eq, finrank_span_eq_card h.linearIndependent, Fintype.card_fin]

/-- Every proper subspace of the kernel leaves a longest chain available,
provided that chain lengths are bounded. -/
private theorem exists_longest_chain (B : ℕ)
    (hb : ∀ k v, IsJordanChain F a k v → k ≤ B)
    {S : Submodule 𝕜 (n → 𝕜)} (hs : S < LinearMap.ker (F a).mulVecLin) :
    ∃ k v, IsJordanChain F a k v ∧ v 0 ∉ S ∧
      ∀ j w, IsJordanChain F a j w → w 0 ∉ S → j ≤ k := by
  classical
  obtain ⟨x, hx, hx'⟩ := Set.exists_of_ssubset hs
  have hx0 : x ≠ 0 := fun h ↦ hx' (h ▸ S.zero_mem)
  have hc : IsJordanChain F a 1 (fun _ ↦ x) :=
    isJordanChain_one_iff.mpr ⟨hx0, by simpa [LinearMap.mem_ker] using hx⟩
  let P := fun j ↦ ∃ w, IsJordanChain F a j w ∧ w 0 ∉ S
  have hP : P 1 := ⟨_, hc, hx'⟩
  obtain ⟨v, hv, hvs⟩ := Nat.findGreatest_spec (hb _ _ hc) hP
  exact ⟨_, v, hv, hvs, fun j w hw hws ↦
    Nat.le_findGreatest (hb _ _ hw) (show P j from ⟨w, hw, hws⟩)⟩

private theorem chain_span_le_ker {d : ℕ} {l : Fin d → ℕ} {u : Fin d → ℕ → n → 𝕜}
    (hc : ∀ j, IsJordanChain F a (l j) (u j)) :
    span 𝕜 (Set.range fun j ↦ u j 0) ≤ LinearMap.ker (F a).mulVecLin := by
  apply span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact (hc j).head_mem_ker

/-- Construct the first `d` chains, keeping maximality at all earlier indices. -/
private theorem exists_chain_prefix (B : ℕ)
    (hb : ∀ k v, IsJordanChain F a k v → k ≤ B)
    (d : ℕ) (hd : d ≤ finrank 𝕜 (LinearMap.ker (F a).mulVecLin)) :
    ∃ (l : Fin d → ℕ) (u : Fin d → ℕ → n → 𝕜),
      (∀ j, IsJordanChain F a (l j) (u j)) ∧
      (LinearIndependent 𝕜 fun j ↦ u j 0) ∧
      ∀ j k v, IsJordanChain F a k v →
        v 0 ∉ span 𝕜 (Set.range fun i : {i : Fin d // i < j} ↦ u i 0) → k ≤ l j := by
  induction d with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0⟩
  | succ d ih =>
    obtain ⟨l, u, hc, hi, hm⟩ := ih (Nat.le_of_succ_le hd)
    have hlt : span 𝕜 (Set.range fun j ↦ u j 0) < LinearMap.ker (F a).mulVecLin := by
      refine lt_of_le_of_ne (chain_span_le_ker hc) fun he ↦ ?_
      rw [← he, finrank_span_eq_card hi, Fintype.card_fin] at hd
      omega
    obtain ⟨k, v, hv, hvs, hmax⟩ := exists_longest_chain B hb hlt
    let w : Fin (d + 1) → ℕ → n → 𝕜 := Fin.snoc u v
    refine ⟨Fin.snoc l k, w, ?_, ?_, ?_⟩
    · intro j
      cases j using Fin.lastCases <;> simp [w, hv, hc]
    · have he : (fun j ↦ w j 0) = Fin.snoc (fun j ↦ u j 0) (v 0) := by
        funext j
        cases j using Fin.lastCases <;> simp [w]
      rw [he]
      exact hi.finSnoc hvs
    · intro j b x hx hn
      cases j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        refine hmax b x hx fun h ↦ hn (span_mono ?_ h)
        rintro _ ⟨i, rfl⟩
        exact ⟨⟨i.castSucc, i.castSucc_lt_last⟩, by simp [w]⟩
      | cast i =>
        rw [Fin.snoc_castSucc]
        refine hm i b x hx fun h ↦ hn (span_mono ?_ h)
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨j.val.castSucc, Fin.castSucc_lt_castSucc_iff.mpr j.property⟩, by simp [w]⟩

/-- Bounded chain lengths suffice for a complete system, even for rectangular matrices. -/
theorem exists_isCompleteJordanSystem_of_bounded (B : ℕ)
    (hb : ∀ k v, IsJordanChain F a k v → k ≤ B) :
    ∃ (l : Fin (finrank 𝕜 (LinearMap.ker (F a).mulVecLin)) → ℕ) (u : _ → ℕ → n → 𝕜),
      IsCompleteJordanSystem F a _ l u := by
  obtain ⟨l, u, hc, hi, hm⟩ := exists_chain_prefix B hb _ le_rfl
  refine ⟨l, u, hc, hi, Submodule.eq_of_le_of_finrank_eq (chain_span_le_ker hc) ?_, hm⟩
  rw [finrank_span_eq_card hi, Fintype.card_fin]

/-- An analytic matrix function with determinant of finite order at `a` admits a
complete system of Jordan chains there, one per dimension of the kernel. -/
theorem exists_isCompleteJordanSystem [DecidableEq n]
    {A : 𝕜 → Matrix n n 𝕜} (hA : ∀ r c, AnalyticAt 𝕜 (fun z ↦ A z r c) a)
    (hreg : analyticOrderAt (fun z ↦ (A z).det) a ≠ ⊤) :
    ∃ (l : Fin (finrank 𝕜 (LinearMap.ker (A a).mulVecLin)) → ℕ) (u : _ → ℕ → n → 𝕜),
      IsCompleteJordanSystem A a _ l u := by
  refine exists_isCompleteJordanSystem_of_bounded
    (analyticOrderAt (fun z ↦ (A z).det) a).toNat fun k v h ↦ ?_
  rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hreg]
  exact h.le_analyticOrderAt_det hA

end TauCeti
