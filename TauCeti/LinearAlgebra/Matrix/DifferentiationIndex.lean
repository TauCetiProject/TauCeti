/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.WeierstrassForm
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The differentiation index of a linear differential-algebraic equation

Differentiating the linear constant-coefficient equation `B u' + A u = d` `ℓ` times gives the
*derivative array*

  `B u^(i+1) + A u^(i) = d^(i)`, `i = 0, …, ℓ`,

which reads `M_ℓ (u', …, u^(ℓ+1)) = N_ℓ u + (d, …, d^(ℓ))` with the *inflated matrix* `M_ℓ`
(`B` on the block diagonal, `A` on the block subdiagonal) and `N_ℓ` (`-A` in the first block row,
zero below). The array determines `u'` from `u` and the derivatives of `d` when `M_ℓ` is
*1-full*: some invertible `R` brings `M_ℓ` to the form `R M_ℓ = diag (1, H)` in the first block
row and column. The *differentiation index* of the pencil is the least level `ℓ` at which `M_ℓ`
is 1-full and `(M_ℓ, N_ℓ)` has full row rank.

Over a field, `M` is 1-full exactly when every vector of its kernel vanishes in the first block
(`Matrix.isOneFull_iff`). In the coordinates of a Weierstrass form `P B Q = diag (1, N)`,
`P A Q = diag (C, 1)` of a regular pencil, the kernel of `M_ℓ` consists of the chains
`w₀ = (-N)^ℓ w_ℓ`, …, `w_ℓ` with `N^(ℓ+1) w_ℓ = 0` in the nilpotent block, so `M_ℓ` is 1-full
exactly when `N^ℓ = 0`; and `(M_ℓ, N_ℓ)` has full row rank at every level, because the transposed
system has only the zero solution. Hence the differentiation index of a regular pencil is the
nilpotency index of the nilpotent block of any of its Weierstrass forms.

## Main definitions

* `Matrix.inflatedMatrix B A ℓ`, `Matrix.inflatedRhsMatrix A ℓ`: the matrices `M_ℓ` and `N_ℓ`
  of the derivative array.
* `Matrix.IsOneFull M`: 1-fullness of a block matrix with respect to its first block.
* `Matrix.diffIndexSet B A`, `Matrix.diffIndex B A`: the admissible levels and the
  differentiation index.

## Main results

* `Matrix.isOneFull_iff`: over a field, `M` is 1-full if and only if `M v = 0` forces the first
  block of `v` to vanish.
* `TauCeti.WeierstrassForm.isOneFull_inflatedMatrix_iff`: `M_ℓ` is 1-full if and only if
  `N ^ ℓ = 0`.
* `TauCeti.WeierstrassForm.rank_fromCols_inflatedMatrix`: `(M_ℓ, N_ℓ)` has full row rank.
* `TauCeti.WeierstrassForm.diffIndex_eq_nilpotencyClass`: the differentiation index of a regular
  pencil exists and is the nilpotency index of the nilpotent block of any Weierstrass form.

## References

* P. Kunkel and V. Mehrmann, *Differential-Algebraic Equations: Analysis and Numerical
  Solution*, 2nd ed., EMS Press, 2024, (3.2.1), Definitions 3.3.7 and 3.3.9, and
  Theorem 3.3.10.
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, 2nd ed., Springer,
  1996, Definition VII.1.2 and the remark after (1.12).
-/

public section

noncomputable section

open Module

namespace Matrix

variable {K m : Type*}

section Defs

/-- The *inflated matrix* `M_ℓ` of the derivative array of `B u' + A u = d`: the
`(ℓ + 1) × (ℓ + 1)` block matrix with `B` on the block diagonal and `A` on the block
subdiagonal. Its block row `i` is the `i`-th derivative `B u^(i+1) + A u^(i)` of the equation,
read as a function of `(u', …, u^(ℓ+1))`. -/
def inflatedMatrix [Zero K] (B A : Matrix m m K) (ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K :=
  of fun x y ↦ if x.1 = y.1 then B x.2 y.2 else if (x.1 : ℕ) = y.1 + 1 then A x.2 y.2 else 0

@[simp]
theorem inflatedMatrix_apply [Zero K] (B A : Matrix m m K) (ℓ : ℕ) (x y : Fin (ℓ + 1) × m) :
    inflatedMatrix B A ℓ x y =
      if x.1 = y.1 then B x.2 y.2 else if (x.1 : ℕ) = y.1 + 1 then A x.2 y.2 else 0 :=
  (rfl)

/-- The matrix `N_ℓ` of the derivative array of `B u' + A u = d`: `-A` in the first block row
and zero below, so that the array reads `M_ℓ (u', …, u^(ℓ+1)) = N_ℓ u + (d, …, d^(ℓ))`. -/
def inflatedRhsMatrix [Zero K] [Neg K] (A : Matrix m m K) (ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × m) m K :=
  of fun x b ↦ if x.1 = 0 then -A x.2 b else 0

@[simp]
theorem inflatedRhsMatrix_apply [Zero K] [Neg K] (A : Matrix m m K) (ℓ : ℕ)
    (x : Fin (ℓ + 1) × m) (b : m) :
    inflatedRhsMatrix A ℓ x b = if x.1 = 0 then -A x.2 b else 0 :=
  (rfl)

variable [CommRing K] [Fintype m] [DecidableEq m]

/-- A square block matrix `M` with `ℓ + 1` block rows and columns indexed by `m` is *1-full* when
some invertible `R` makes the first block row of `R M` equal to `(1, 0)` and its first block
column equal to `(1, 0)ᵀ`, that is `R M = diag (1, H)` for some `H`. -/
def IsOneFull {ℓ : ℕ} (M : Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K) : Prop :=
  ∃ R : Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K, IsUnit R.det ∧
    ∀ x y, (x.1 = 0 ∨ y.1 = 0) → (R * M) x y = if x = y then 1 else 0

theorem isOneFull_def {ℓ : ℕ} (M : Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K) :
    IsOneFull M ↔ ∃ R : Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K, IsUnit R.det ∧
      ∀ x y, (x.1 = 0 ∨ y.1 = 0) → (R * M) x y = if x = y then 1 else 0 :=
  Iff.rfl

/-- The levels `ℓ` of the derivative array at which `M_ℓ` is 1-full and the matrix `(M_ℓ, N_ℓ)`
has full row rank `(ℓ + 1) |m|`. -/
def diffIndexSet (B A : Matrix m m K) : Set ℕ :=
  {ℓ | IsOneFull (inflatedMatrix B A ℓ) ∧
    (fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ)).rank = (ℓ + 1) * Fintype.card m}

theorem mem_diffIndexSet_iff {B A : Matrix m m K} {ℓ : ℕ} :
    ℓ ∈ diffIndexSet B A ↔ IsOneFull (inflatedMatrix B A ℓ) ∧
      (fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ)).rank =
        (ℓ + 1) * Fintype.card m :=
  Iff.rfl

/-- The *differentiation index* of the pencil `λ B + A`: the least level of `diffIndexSet B A`
(and `0` if there is none). -/
def diffIndex (B A : Matrix m m K) : ℕ := sInf (diffIndexSet B A)

theorem diffIndex_def (B A : Matrix m m K) : diffIndex B A = sInf (diffIndexSet B A) :=
  (rfl)

end Defs

/-! ### Products with the matrices of the derivative array -/

section Mul

variable [Fintype m] [NonUnitalNonAssocSemiring K] (B A : Matrix m m K) {ℓ : ℕ}

/-- The first block of `M_ℓ v` is `B v₀`. -/
theorem inflatedMatrix_mulVec_zero (v : Fin (ℓ + 1) × m → K) (a : m) :
    (inflatedMatrix B A ℓ *ᵥ v) (0, a) = (B *ᵥ fun b ↦ v (0, b)) a := by
  simp only [mulVec, dotProduct, inflatedMatrix_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single 0 fun j hj ↦ by simp [Ne.symm hj]]
  simp

/-- The block `i + 1` of `M_ℓ v` is `B vᵢ₊₁ + A vᵢ`. -/
theorem inflatedMatrix_mulVec_succ (v : Fin (ℓ + 1) × m → K) (i : Fin ℓ) (a : m) :
    (inflatedMatrix B A ℓ *ᵥ v) (i.succ, a) =
      (B *ᵥ fun b ↦ v (i.succ, b)) a + (A *ᵥ fun b ↦ v (i.castSucc, b)) a := by
  simp only [mulVec, dotProduct, inflatedMatrix_apply, Fintype.sum_prod_type]
  have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
  rw [Fintype.sum_eq_add i.succ i.castSucc hne fun j hj ↦ ?_]
  · simp [hne]
  · have : (i : ℕ) ≠ j := fun h ↦ hj.2 (Fin.ext (by simp [h]))
    simp [Ne.symm hj.1, this]

/-- The last block of `z M_ℓ` is `z_ℓ B`. -/
theorem vecMul_inflatedMatrix_last (z : Fin (ℓ + 1) × m → K) (b : m) :
    (z ᵥ* inflatedMatrix B A ℓ) (Fin.last ℓ, b) = ((fun a ↦ z (Fin.last ℓ, a)) ᵥ* B) b := by
  simp only [vecMul, dotProduct, inflatedMatrix_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (Fin.last ℓ) fun j hj ↦ ?_]
  · simp
  · have : (j : ℕ) ≠ ℓ + 1 := by have := j.isLt; omega
    simp [hj, this]

/-- The block `i` of `z M_ℓ`, for `i < ℓ`, is `zᵢ B + zᵢ₊₁ A`. -/
theorem vecMul_inflatedMatrix_castSucc (z : Fin (ℓ + 1) × m → K) (i : Fin ℓ) (b : m) :
    (z ᵥ* inflatedMatrix B A ℓ) (i.castSucc, b) =
      ((fun a ↦ z (i.castSucc, a)) ᵥ* B) b + ((fun a ↦ z (i.succ, a)) ᵥ* A) b := by
  simp only [vecMul, dotProduct, inflatedMatrix_apply, Fintype.sum_prod_type]
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  rw [Fintype.sum_eq_add i.castSucc i.succ hne fun j hj ↦ ?_]
  · simp [hne.symm]
  · have : (j : ℕ) ≠ i + 1 := fun h ↦ hj.2 (Fin.ext (by simpa using h))
    simp [hj.1, this]

/-- `M_ℓ v = 0` exactly when `B v₀ = 0` and `B vᵢ₊₁ + A vᵢ = 0` for `i < ℓ`. -/
theorem inflatedMatrix_mulVec_eq_zero_iff (v : Fin (ℓ + 1) × m → K) :
    inflatedMatrix B A ℓ *ᵥ v = 0 ↔ (B *ᵥ fun b ↦ v (0, b)) = 0 ∧
      ∀ i : Fin ℓ, ((B *ᵥ fun b ↦ v (i.succ, b)) + A *ᵥ fun b ↦ v (i.castSucc, b)) = 0 := by
  simp only [funext_iff, Prod.forall,
    Fin.forall_fin_succ (P := fun i ↦ ∀ a, (inflatedMatrix B A ℓ *ᵥ v) (i, a) = 0),
    inflatedMatrix_mulVec_zero, inflatedMatrix_mulVec_succ, Pi.add_apply, Pi.zero_apply]

/-- `z M_ℓ = 0` exactly when `zᵢ B + zᵢ₊₁ A = 0` for `i < ℓ` and `z_ℓ B = 0`. -/
theorem vecMul_inflatedMatrix_eq_zero_iff (z : Fin (ℓ + 1) × m → K) :
    z ᵥ* inflatedMatrix B A ℓ = 0 ↔
      (∀ i : Fin ℓ, ((fun a ↦ z (i.castSucc, a)) ᵥ* B + (fun a ↦ z (i.succ, a)) ᵥ* A) = 0) ∧
        (fun a ↦ z (Fin.last ℓ, a)) ᵥ* B = 0 := by
  simp only [funext_iff, Prod.forall,
    Fin.forall_fin_succ' (P := fun i ↦ ∀ a, (z ᵥ* inflatedMatrix B A ℓ) (i, a) = 0),
    vecMul_inflatedMatrix_castSucc, vecMul_inflatedMatrix_last, Pi.add_apply, Pi.zero_apply]

end Mul

/-- `z N_ℓ = -z₀ A`. -/
theorem vecMul_inflatedRhsMatrix [Fintype m] [NonUnitalNonAssocRing K] (A : Matrix m m K)
    {ℓ : ℕ} (z : Fin (ℓ + 1) × m → K) :
    z ᵥ* inflatedRhsMatrix A ℓ = -((fun a ↦ z (0, a)) ᵥ* A) := by
  ext b
  simp only [vecMul, dotProduct, inflatedRhsMatrix_apply, Fintype.sum_prod_type, Pi.neg_apply]
  rw [Fintype.sum_eq_single 0 fun j hj ↦ by simp [hj]]
  simp [← Finset.sum_neg_distrib]

/-! ### 1-fullness over a field -/

section Field

variable [Field K] [Fintype m] [DecidableEq m] {ℓ : ℕ}

omit [Fintype m] [DecidableEq m] in
/-- Given `L` and `u` with `L u = 1`, where `u` maps into vectors on `Fin (ℓ + 1) × m` and `L`
maps them back to the first block, there is an injective `Φ` whose first block is `L` and which
sends `u c` to `c` placed in the first block. With `s` that inclusion, `π` the projection onto
the first block and `σ` an isomorphism from `ker L` onto `ker π` (the two kernels have the same
dimension), `Φ = s L + σ (1 - u L)`. -/
private theorem exists_injective_of_leftInverse [Finite m]
    (L : (Fin (ℓ + 1) × m → K) →ₗ[K] m → K) (u : (m → K) →ₗ[K] Fin (ℓ + 1) × m → K)
    (hLu : ∀ c, L (u c) = c) :
    ∃ Φ : (Fin (ℓ + 1) × m → K) →ₗ[K] Fin (ℓ + 1) × m → K, Function.Injective Φ ∧
      (∀ x a, Φ x (0, a) = L x a) ∧ ∀ c, Φ (u c) = fun x ↦ if x.1 = 0 then c x.2 else 0 := by
  let π : (Fin (ℓ + 1) × m → K) →ₗ[K] m → K := LinearMap.funLeft K K fun a ↦ (0, a)
  let s : (m → K) →ₗ[K] Fin (ℓ + 1) × m → K :=
    LinearMap.pi fun x ↦ if x.1 = 0 then LinearMap.proj x.2 else 0
  have hπs (c : m → K) : π (s c) = c := by ext a; simp [π, s]
  have hfin : finrank K (LinearMap.ker L) = finrank K (LinearMap.ker π) := by
    have h₁ := L.finrank_range_add_finrank_ker
    have h₂ := π.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr fun c ↦ ⟨_, hLu c⟩, finrank_top] at h₁
    rw [LinearMap.range_eq_top.mpr fun c ↦ ⟨_, hπs c⟩, finrank_top] at h₂
    omega
  let σ := LinearEquiv.ofFinrankEq _ _ hfin
  -- The projection `1 - u L` onto `ker L`.
  let p : (Fin (ℓ + 1) × m → K) →ₗ[K] LinearMap.ker L :=
    (LinearMap.id - u ∘ₗ L).codRestrict _ fun x ↦ by simp [hLu]
  have hp (x : Fin (ℓ + 1) × m → K) : (p x : Fin (ℓ + 1) × m → K) = x - u (L x) := rfl
  let Φ := s ∘ₗ L + (LinearMap.ker π).subtype ∘ₗ σ.toLinearMap ∘ₗ p
  have hπΦ (x : Fin (ℓ + 1) × m → K) : π (Φ x) = L x := by
    have := (σ (p x)).property
    rw [LinearMap.mem_ker] at this
    simp [Φ, hπs, this]
  refine ⟨Φ, (injective_iff_map_eq_zero Φ).mpr fun x hx ↦ ?_, fun x a ↦ congr_fun (hπΦ x) a,
    fun c ↦ ?_⟩
  · have hLx : L x = 0 := by rw [← hπΦ, hx, map_zero]
    have hpx : p x = 0 := σ.injective <| Subtype.ext <| by simpa [Φ, hLx] using hx
    simpa [hp, hLx] using congrArg Subtype.val hpx
  · have : p (u c) = 0 := Subtype.ext (by rw [hp, hLu, sub_self, ZeroMemClass.coe_zero])
    ext x
    by_cases hx : x.1 = 0 <;> simp [Φ, hLu, this, s, hx]

/-- If `M v = 0` forces the first block of `v` to vanish, then `M` is 1-full: the projection onto
the first block factors as `L M`, and the matrix of the map `Φ` of
`exists_injective_of_leftInverse` for `u c = M (c ⊕ 0)` is the required `R`. -/
private theorem isOneFull_of_forall_mulVec_eq_zero
    {M : Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K}
    (h : ∀ v, M *ᵥ v = 0 → ∀ a, v (0, a) = 0) : IsOneFull M := by
  -- Each coordinate of the first block factors through `M`, since it vanishes on `ker M`.
  have hφ (a : m) : ∃ φ : Dual K (Fin (ℓ + 1) × m → K),
      φ ∘ₗ M.mulVecLin = LinearMap.proj (0, a) := by
    have hmem : (LinearMap.proj (0, a) : Dual K (Fin (ℓ + 1) × m → K)) ∈
        (LinearMap.ker M.mulVecLin).dualAnnihilator :=
      (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦ h v hv a
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    exact ⟨φ, hφ⟩
  choose φ hφ using hφ
  let L : (Fin (ℓ + 1) × m → K) →ₗ[K] m → K := LinearMap.pi φ
  have hLM (v : Fin (ℓ + 1) × m → K) (a : m) : L (M *ᵥ v) a = v (0, a) :=
    LinearMap.congr_fun (hφ a) v
  let s : (m → K) →ₗ[K] Fin (ℓ + 1) × m → K :=
    LinearMap.pi fun x ↦ if x.1 = 0 then LinearMap.proj x.2 else 0
  have hs (c : m → K) : s c = fun x ↦ if x.1 = 0 then c x.2 else 0 := by
    ext x
    by_cases hx : x.1 = 0 <;> simp [s, hx]
  obtain ⟨Φ, hinj, hΦL, hΦu⟩ := exists_injective_of_leftInverse L (M.mulVecLin ∘ₗ s)
    fun c ↦ funext fun a ↦ by simp [hLM, hs]
  refine ⟨LinearMap.toMatrix' Φ, ?_, ?_⟩
  · rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    rwa [show (LinearMap.toMatrix' Φ).mulVec = Φ from funext (LinearMap.toMatrix'_mulVec Φ)]
  · have hentry (x y : Fin (ℓ + 1) × m) :
        (LinearMap.toMatrix' Φ * M) x y = Φ (M *ᵥ Pi.single y 1) x := by
      rw [← LinearMap.toMatrix'_mulVec, mulVec_mulVec, mulVec_single_one, col_apply]
    rintro ⟨i, a⟩ ⟨j, b⟩ (rfl | rfl)
    · rw [hentry, hΦL, hLM]
      simp [Pi.single_apply, eq_comm]
    · have hsb : Pi.single ((0 : Fin (ℓ + 1)), b) (1 : K) = s (Pi.single b 1) := by
        rw [hs]
        ext ⟨k, c⟩
        by_cases hk : k = 0 <;> simp [hk, Pi.single_apply, Prod.ext_iff]
      have := hΦu (Pi.single b 1)
      rw [LinearMap.comp_apply, mulVecLin_apply] at this
      rw [hentry, hsb, this]
      by_cases hi : i = 0 <;> simp [hi, Pi.single_apply, Prod.ext_iff]

/-- **1-fullness through the kernel**: over a field, a block matrix `M` is 1-full if and only if
every `v` with `M v = 0` vanishes in the first block. -/
theorem isOneFull_iff {M : Matrix (Fin (ℓ + 1) × m) (Fin (ℓ + 1) × m) K} :
    IsOneFull M ↔ ∀ v, M *ᵥ v = 0 → ∀ a, v (0, a) = 0 := by
  refine ⟨fun ⟨R, _, hR⟩ v hv a ↦ ?_, isOneFull_of_forall_mulVec_eq_zero⟩
  have h : ((R * M) *ᵥ v) (0, a) = 0 := by rw [← mulVec_mulVec, hv, mulVec_zero, Pi.zero_apply]
  rw [mulVec, dotProduct, Finset.sum_congr rfl fun y _ ↦ by rw [hR (0, a) y (Or.inl rfl)],
    Fintype.sum_eq_single (0, a) fun y hy ↦ by simp [Ne.symm hy]] at h
  simpa using h

end Field

end Matrix

namespace TauCeti.WeierstrassForm

open Matrix

variable {K : Type*} [Field K] {n : ℕ} {B A : Matrix (Fin n) (Fin n) K} (W : WeierstrassForm B A)
  {ℓ : ℕ}

/-- `-Q (y ⊕ w) = Q (-y ⊕ -w)`. -/
private theorem neg_Q_mulVec (y : Fin W.r → K) (w : Fin W.q → K) :
    -(W.Q *ᵥ (Sum.elim y w ∘ W.e.symm)) = W.Q *ᵥ (Sum.elim (-y) (-w) ∘ W.e.symm) := by
  rw [← mulVec_neg]
  congr 1
  funext i
  simp only [Pi.neg_apply, Function.comp_apply]
  rcases W.e.symm i with j | j <;> rfl

/-- The kernel of `M_ℓ` in the coordinates of a Weierstrass form: for `vᵢ = Q (yᵢ ⊕ wᵢ)`,
`M_ℓ v = 0` exactly when `y₀ = 0`, `N w₀ = 0`, `yᵢ₊₁ = -C yᵢ` and `N wᵢ₊₁ = -wᵢ`. -/
private theorem inflatedMatrix_mulVec_eq_zero_iff_coord (y : Fin (ℓ + 1) → Fin W.r → K)
    (w : Fin (ℓ + 1) → Fin W.q → K) :
    inflatedMatrix B A ℓ *ᵥ (fun x ↦ (W.Q *ᵥ (Sum.elim (y x.1) (w x.1) ∘ W.e.symm)) x.2) = 0 ↔
      (y 0 = 0 ∧ W.N *ᵥ w 0 = 0) ∧
        ∀ i : Fin ℓ, y i.succ = W.C *ᵥ -y i.castSucc ∧ W.N *ᵥ w i.succ = -w i.castSucc := by
  have h0 : A *ᵥ W.Q *ᵥ (Sum.elim (0 : Fin W.r → K) 0 ∘ W.e.symm) = 0 := by
    simp [Sum.elim_zero_zero]
  rw [inflatedMatrix_mulVec_eq_zero_iff]
  dsimp only
  refine and_congr ?_ (forall_congr' fun i ↦ ?_)
  · rw [← h0, W.B_mulVec_eq_A_mulVec_iff, mulVec_zero]
  · rw [add_eq_zero_iff_eq_neg, ← mulVec_neg, W.neg_Q_mulVec, W.B_mulVec_eq_A_mulVec_iff]

/-- If `N` is nilpotent and `N^(ℓ+1) w = 0` implies `N^ℓ w = 0`, then `N^ℓ = 0`: the kernels of
the powers of a nilpotent matrix grow strictly until they exhaust the space. -/
private theorem pow_eq_zero_of_forall {q : ℕ} {N : Matrix (Fin q) (Fin q) K} (hN : IsNilpotent N)
    (h : ∀ w, N ^ (ℓ + 1) *ᵥ w = 0 → N ^ ℓ *ᵥ w = 0) : N ^ ℓ = 0 := by
  obtain ⟨k, hk⟩ := hN
  have hker : LinearMap.ker (N.mulVecLin ^ ℓ) = LinearMap.ker (N.mulVecLin ^ ℓ.succ) := by
    refine le_antisymm (fun w hw ↦ ?_) fun w hw ↦ ?_ <;>
      simp only [LinearMap.mem_ker, ← mulVecLin_pow, mulVecLin_apply] at hw ⊢
    · rw [pow_succ', ← mulVec_mulVec, hw, mulVec_zero]
    · exact h w hw
  have := Module.End.ker_pow_constant hker k
  rw [← mulVecLin_pow, ← mulVecLin_pow, pow_add, hk, mul_zero, mulVecLin_zero,
    LinearMap.ker_zero, LinearMap.ker_eq_top] at this
  rwa [← mulVecLin_zero, mulVecLin_inj] at this

/-- **1-fullness of the inflated matrix**: for a pencil with a Weierstrass form, `M_ℓ` is 1-full
if and only if the nilpotent block satisfies `N ^ ℓ = 0`. -/
theorem isOneFull_inflatedMatrix_iff : IsOneFull (inflatedMatrix B A ℓ) ↔ W.N ^ ℓ = 0 := by
  rw [isOneFull_iff]
  constructor
  · intro h
    refine pow_eq_zero_of_forall W.isNilpotent_N fun w hw ↦ ?_
    -- The chain `vᵢ = Q (0 ⊕ (-1)^i N^(ℓ-i) w)` lies in the kernel of `M_ℓ`, so `v₀ = 0`.
    have hv := h _ ((W.inflatedMatrix_mulVec_eq_zero_iff_coord (fun _ ↦ 0)
      fun i ↦ (-1 : K) ^ (i : ℕ) • (W.N ^ (ℓ - i) *ᵥ w)).mpr ⟨⟨rfl, ?_⟩, fun i ↦ ⟨by simp, ?_⟩⟩)
    · have h0 : W.Q *ᵥ (Sum.elim 0 (W.N ^ ℓ *ᵥ w) ∘ W.e.symm) = 0 := funext fun a ↦ by
        simpa using hv a
      rwa [← W.submatrix_Q_mulVec, ← mulVec_zero (W.Q.submatrix id (W.e ∘ Sum.inr)),
        W.mulVec_submatrix_Q_injective.eq_iff] at h0
    · rw [Fin.val_zero, pow_zero, one_smul, Nat.sub_zero, mulVec_mulVec, ← pow_succ', hw]
    · have hi : ℓ - i.castSucc = ℓ - i.succ + 1 := by simp; omega
      rw [hi, mulVec_smul, mulVec_mulVec, ← pow_succ', Fin.val_succ, Fin.val_castSucc, pow_succ,
        mul_neg_one, neg_smul]
  · intro hN v hv a
    choose y w hyw using fun i ↦ W.exists_eq_Q_mulVec fun b ↦ v (i, b)
    have hv' : v = fun x ↦ (W.Q *ᵥ (Sum.elim (y x.1) (w x.1) ∘ W.e.symm)) x.2 :=
      funext fun x ↦ congr_fun (hyw x.1) x.2
    rw [hv', W.inflatedMatrix_mulVec_eq_zero_iff_coord] at hv
    obtain ⟨⟨hy0, -⟩, hsucc⟩ := hv
    -- Along the chain, `N^k w_k = (-1)^k w₀`; at `k = ℓ` this vanishes.
    have hw (k : ℕ) (hk : k ≤ ℓ) : W.N ^ k *ᵥ w ⟨k, by omega⟩ = (-1 : K) ^ k • w 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := (hsucc ⟨k, by omega⟩).2
        simp only [Fin.succ_mk, Fin.castSucc_mk] at this
        rw [pow_succ, ← mulVec_mulVec, this, mulVec_neg, ih (by omega), pow_succ, mul_neg_one,
          neg_smul]
    have hw0 : w 0 = 0 := by
      have := hw ℓ le_rfl
      rw [hN, zero_mulVec, eq_comm, smul_eq_zero] at this
      exact this.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [hv']
    simp [hy0, hw0, Sum.elim_zero_zero]

include W in
/-- The transposed derivative array has only the zero solution: if `A u₀ = 0`,
`B uᵢ + A uᵢ₊₁ = 0` for `i < ℓ` and `B u_ℓ = 0`, then `u = 0`. In the coordinates
`uᵢ = Q (αᵢ ⊕ γᵢ)` of a Weierstrass form, `γ₀ = 0` and `γᵢ₊₁ = -N γᵢ`, while `α_ℓ = 0` and
`αᵢ = -C αᵢ₊₁`. -/
private theorem eq_zero_of_mulVec_chain (u : Fin (ℓ + 1) → Fin n → K) (h0 : A *ᵥ u 0 = 0)
    (hs : ∀ i : Fin ℓ, B *ᵥ u i.castSucc + A *ᵥ u i.succ = 0) (hl : B *ᵥ u (Fin.last ℓ) = 0) :
    u = 0 := by
  choose α γ hαγ using fun i ↦ W.exists_eq_Q_mulVec (u i)
  have hA0 : A *ᵥ W.Q *ᵥ (Sum.elim (0 : Fin W.r → K) 0 ∘ W.e.symm) = 0 := by
    simp [Sum.elim_zero_zero]
  have hB0 : B *ᵥ W.Q *ᵥ (Sum.elim (0 : Fin W.r → K) 0 ∘ W.e.symm) = 0 := by
    simp [Sum.elim_zero_zero]
  have hγ0 : γ 0 = 0 := by
    rw [hαγ, ← hB0, eq_comm, W.B_mulVec_eq_A_mulVec_iff] at h0
    simpa [eq_comm] using h0.2
  have hαl : α (Fin.last ℓ) = 0 := by
    rw [hαγ, ← hA0, W.B_mulVec_eq_A_mulVec_iff] at hl
    simpa using hl.1
  have hstep (i : Fin ℓ) :
      α i.castSucc = W.C *ᵥ -α i.succ ∧ W.N *ᵥ γ i.castSucc = -γ i.succ := by
    have := hs i
    rw [hαγ, hαγ, add_eq_zero_iff_eq_neg, ← mulVec_neg, W.neg_Q_mulVec] at this
    exact W.B_mulVec_eq_A_mulVec_iff.mp this
  have hγ (i : Fin (ℓ + 1)) : γ i = 0 := by
    induction i using Fin.induction with
    | zero => exact hγ0
    | succ i ih => rw [← neg_neg (γ i.succ), ← (hstep i).2, ih, mulVec_zero, neg_zero]
  have hα (i : Fin (ℓ + 1)) : α i = 0 := by
    induction i using Fin.reverseInduction with
    | last => exact hαl
    | cast i ih => rw [(hstep i).1, ih, neg_zero, mulVec_zero]
  funext i
  rw [hαγ i, hα i, hγ i]
  simp [Sum.elim_zero_zero]

include W in
/-- **The rank condition of the derivative array**: for a pencil with a Weierstrass form,
`(M_ℓ, N_ℓ)` has full row rank `(ℓ + 1) n` at every level `ℓ`. -/
theorem rank_fromCols_inflatedMatrix :
    (fromCols (inflatedMatrix B A ℓ) (inflatedRhsMatrix A ℓ)).rank = (ℓ + 1) * n := by
  rw [show (ℓ + 1) * n = Fintype.card (Fin (ℓ + 1) × Fin n) by simp]
  refine (vecMul_injective_iff.mp ((injective_iff_map_eq_zero' (vecMulLinear _)).mpr
    fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩)).rank_matrix
  -- `z (M_ℓ, N_ℓ) = 0` is the transposed derivative array of the transposed pencil.
  rw [vecMulLinear_apply, vecMul_fromCols, ← Sum.elim_zero_zero, Sum.elim_eq_iff,
    vecMul_inflatedMatrix_eq_zero_iff, vecMul_inflatedRhsMatrix, neg_eq_zero] at hz
  obtain ⟨⟨hs, hl⟩, h0⟩ := hz
  have := W.transpose.eq_zero_of_mulVec_chain (fun i a ↦ z (i, a))
    (by simpa [mulVec_transpose] using h0) (fun i ↦ by simpa [mulVec_transpose] using hs i)
    (by simpa [mulVec_transpose] using hl)
  ext ⟨i, a⟩
  exact congr_fun (congr_fun this i) a

/-- In terms of a Weierstrass form, the admissible levels of the derivative array are the `ℓ`
with `N ^ ℓ = 0`. -/
theorem diffIndexSet_eq : diffIndexSet B A = {ℓ | W.N ^ ℓ = 0} := by
  ext ℓ
  rw [mem_diffIndexSet_iff, W.isOneFull_inflatedMatrix_iff, W.rank_fromCols_inflatedMatrix,
    Fintype.card_fin]
  simp

/-- **The differentiation index is the nilpotency index**: for a pencil with a Weierstrass form,
in particular for a regular pencil, some level of the derivative array is admissible, and the
differentiation index is the nilpotency index of the nilpotent block `N`. -/
theorem diffIndex_eq_nilpotencyClass :
    (diffIndexSet B A).Nonempty ∧ diffIndex B A = nilpotencyClass W.N := by
  rw [diffIndex_def, W.diffIndexSet_eq]
  exact ⟨W.isNilpotent_N, by simp only [nilpotencyClass]⟩

end TauCeti.WeierstrassForm
