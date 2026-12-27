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
* `TauCeti.IsCompleteJordanSystem.antitone` orders the partial multiplicities.
* `TauCeti.isLeftJordanChain_iff` reduces left chains to right chains of the transpose.
* `TauCeti.IsJordanChain.le_analyticOrderAt_det` bounds a chain's length by the order
  of the determinant, using the adjugate over the ring of Taylor series.
* `TauCeti.exists_isCompleteJordanSystem` gives a complete system whenever the determinant
  has finite order, including the empty system at regular points.

See Güttel and Tisseur, *The nonlinear eigenvalue problem* (2017), Definition 2.3
and Theorem 2.1.
-/

public noncomputable section

namespace TauCeti

open Matrix PowerSeries
open scoped PowerSeries

variable {𝕜 n m : Type*} [NontriviallyNormedField 𝕜]

/-- The order-`j` Taylor coefficient of each entry at `a`. -/
def taylorCoeff (F : 𝕜 → Matrix m n 𝕜) (a : 𝕜) (j : ℕ) : Matrix m n 𝕜 :=
  Matrix.of fun r c ↦ coeff j (taylorSeries (fun z ↦ F z r c) a)

@[simp]
theorem taylorCoeff_apply (F : 𝕜 → Matrix m n 𝕜) (a : 𝕜) (j : ℕ) (r : m) (c : n) :
    taylorCoeff F a j r c = coeff j (taylorSeries (fun z ↦ F z r c) a) := (rfl)

/-- For an analytic entry in characteristic zero the coefficient is its normalized derivative. -/
theorem taylorCoeff_apply_eq_iteratedDeriv_div [CompleteSpace 𝕜] [CharZero 𝕜]
    (F : 𝕜 → Matrix m n 𝕜) {a : 𝕜} {r : m} {c : n}
    (h : AnalyticAt 𝕜 (fun z ↦ F z r c) a) (j : ℕ) :
    taylorCoeff F a j r c = iteratedDeriv j (fun z ↦ F z r c) a / (j.factorial : 𝕜) := by
  rw [taylorCoeff_apply, h.coeff_taylorSeries_eq_iteratedDeriv_div]

@[simp]
theorem taylorCoeff_zero (F : 𝕜 → Matrix m n 𝕜) (a : 𝕜) : taylorCoeff F a 0 = F a := by
  ext
  rw [taylorCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_taylorSeries]

@[simp]
theorem taylorCoeff_transpose (F : 𝕜 → Matrix m n 𝕜) (a : 𝕜) (j : ℕ) :
    taylorCoeff (fun z ↦ (F z)ᵀ) a j = (taylorCoeff F a j)ᵀ := by
  ext
  simp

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
      ∀ r, X ^ k ∣ ((Matrix.of fun r c ↦ taylorSeries (fun z ↦ F z r c) a) *ᵥ
        (fun c ↦ PowerSeries.mk fun i ↦ v i c)) r := by
  have he (r : m) (i : ℕ) :
      coeff i (((Matrix.of fun r c ↦ taylorSeries (fun z ↦ F z r c) a) *ᵥ
        (fun c ↦ PowerSeries.mk fun j ↦ v j c)) r) =
        (∑ j ∈ Finset.range (i + 1), taylorCoeff F a j *ᵥ v (i - j)) r := by
    simp only [mulVec, dotProduct, of_apply, map_sum, coeff_mul, Finset.sum_apply]
    rw [Finset.sum_comm (s := Finset.range (i + 1))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j l ↦ coeff j (taylorSeries (fun z ↦ F z r c) a) *
        coeff l (PowerSeries.mk fun t ↦ v t c))]
    simp only [coeff_mk, taylorCoeff_apply]
  simp only [X_pow_dvd_iff, he]
  exact ⟨fun h ↦ ⟨h.pos, h.head_ne_zero, fun r i hi ↦ congrFun (h.coeff_eq_zero i hi) r⟩,
    fun ⟨hk, hv, h⟩ ↦ ⟨hk, hv, fun i hi ↦ funext fun r ↦ h r i hi⟩⟩

variable [DecidableEq n] {A : 𝕜 → Matrix n n 𝕜}

/-- A Jordan chain cannot be longer than the order of vanishing of the determinant. -/
theorem IsJordanChain.le_analyticOrderAt_det (h : IsJordanChain A a k v)
    (hA : ∀ r c, AnalyticAt 𝕜 (fun z ↦ A z r c) a) :
    k ≤ analyticOrderAt (fun z ↦ (A z).det) a := by
  let M := Matrix.of fun r c ↦ taylorSeries (fun z ↦ A z r c) a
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

/-- The partial multiplicities are nonincreasing. -/
theorem IsCompleteJordanSystem.antitone {d : ℕ} {l : Fin d → ℕ}
    {u : Fin d → ℕ → n → 𝕜} (h : IsCompleteJordanSystem F a d l u) : Antitone l := by
  intro i j hij
  refine h.maximal i _ _ (h.chain j) fun hj ↦ h.linearIndependent.notMem_span j (span_mono ?_ hj)
  rintro _ ⟨t, rfl⟩
  exact ⟨t.val, (t.property.trans_le hij).ne, rfl⟩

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
