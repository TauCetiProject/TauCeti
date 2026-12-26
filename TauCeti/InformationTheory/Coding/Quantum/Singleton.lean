/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.InformationTheory.Coding.Quantum.LocalOperator
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# The quantum Singleton bound

A quantum code `Q` on a register of qubits indexed by a finite type `ι` has dimension
`K = Module.finrank ℂ Q`. If `K ≥ 2` and `Q` detects every Pauli error of weight at most `t`
(`Submodule.DetectsUpTo Q t`), then the **quantum Singleton bound**
(`Submodule.finrank_mul_four_pow_le`) asserts that

  `K * 4 ^ t ≤ 2 ^ |ι|`.

For a code of dimension `K = 2 ^ k` (`k ≥ 1`) and distance `d = t + 1`, this reads
`k + 2 * t ≤ |ι|`, i.e. `|ι| - k ≥ 2 * (d - 1)`
(`Submodule.add_two_mul_le_card_of_finrank_eq_two_pow`), and forces `2 * t < |ι|`
(`Submodule.two_mul_lt_card_of_detectsUpTo`). Combined with the bounded-weight Knill–Laflamme
theorem (`Submodule.isCorrectable_pauliOp_iff`), a code of dimension `K ≥ 2` correcting all Pauli
errors of weight at most `e` satisfies `K * 16 ^ e ≤ 2 ^ |ι|` and `4 * e < |ι|`.

## Proof strategy

The argument is a rank form of the entropic proof via reduced density matrices and partial traces,
requiring no von Neumann entropy or spectral calculus for the bound itself:

1. **Rank of Kronecker products** (`Matrix.rank_kronecker`): over any field,
   `(A ⊗ₖ B).rank = A.rank * B.rank`.
2. **Submultiplicativity of rank under partial traces**
   (`Matrix.rank_self_mul_conjTranspose_le_rank_partialTrace` and
   `Matrix.PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft`): for a positive
   semidefinite bipartite matrix `ρ` (or any Gram matrix `N * Nᴴ` over a star-ordered field),
   `ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank`, because left-fixing matrices for
   the two partial traces tensor to a left-fixing matrix for `N`.
3. **Tripartite bound** (`Submodule.finrank_le_two_pow_card_compl_union`): given sets of qubits
   `A` and `B` (first reduced to the disjoint pair `A` and `B \ A`) such that `Q` detects every
   local operator on `A` and every local operator on `B`, an orthonormal basis
   `ψ : Fin K → (ι → ZMod 2) → ℂ` of `Q` determines a state matrix `M` from
   `Fin K × (A → ZMod 2)` to `{i // i ∉ A} → ZMod 2`. Detectability on `A` gives
   `M * Mᴴ = 1 ⊗ₖ ρ_A`, so `M.rank = K * rank (reducedMat ψ A)`, while splitting `{i // i ∉ A}`
   into `B` and `C = (A ∪ B)ᶜ` identifies the partial traces of `Mᴴ * M` with the reduced matrices
   on `B` and `C`. Thus `K * rank_A ≤ rank_B * rank_C` and symmetrically
   `K * rank_B ≤ rank_A * rank_C`; multiplying and cancelling `rank_A * rank_B > 0` yields
   `K ≤ rank_C ≤ 2 ^ |C|`.
4. **Quantum Singleton bound**: taking `|A| = min t |ι|` and `|B| = min t (|ι| - |A|)` gives
   `K ≤ 2 ^ |(A ∪ B)ᶜ|`. When `K ≥ 2`, `(A ∪ B)ᶜ` cannot be empty, so `2 * t < |ι|`,
   `|(A ∪ B)ᶜ| = |ι| - 2 * t`, and `K * 4 ^ t ≤ 2 ^ |ι|`.

## Main results

* `Matrix.rank_kronecker`: `(A ⊗ₖ B).rank = A.rank * B.rank` over any field.
* `Matrix.rank_self_mul_conjTranspose_le_rank_partialTrace`:
  `(N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank * (N * Nᴴ).partialTraceLeft.rank`.
* `Matrix.PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft`:
  `ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank` for positive semidefinite `ρ`.
* `Submodule.finrank_le_two_pow_card_compl_union`: tripartite erasure Singleton bound
  `finrank ℂ Q ≤ 2 ^ (A ∪ B)ᶜ.card`.
* `Submodule.finrank_mul_four_pow_le`: **the quantum Singleton bound**
  `finrank ℂ Q * 4 ^ t ≤ 2 ^ Fintype.card ι`.
* `Submodule.two_mul_lt_card_of_detectsUpTo`: `2 * t < Fintype.card ι`.
* `Submodule.add_two_mul_le_card_of_finrank_eq_two_pow`: `k + 2 * t ≤ Fintype.card ι`.
* `Submodule.finrank_mul_sixteen_pow_le_of_isCorrectable`:
  `finrank ℂ Q * 16 ^ e ≤ 2 ^ Fintype.card ι` for codes correcting Pauli errors of weight `≤ e`.

## References

* E. Knill and R. Laflamme, *A theory of quantum error-correcting codes*, Physical Review A 55
  (1997), Theorem 5.1, p. 26; arXiv:quant-ph/9604034.
* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), equation (38), p. 8;
  arXiv:0904.2557.
-/

public section

open Matrix Module

open scoped ComplexOrder Kronecker

namespace Matrix

/-! ### Rank of Kronecker products -/

/-- Outer products of two finite linearly independent families of vectors over a field are
linearly independent. -/
private theorem linearIndependent_prod_mul {K m₁ m₂ α β : Type*} [Field K]
    [Finite α] [Finite β] {u : α → m₁ → K} {v : β → m₂ → K}
    (hu : LinearIndependent K u) (hv : LinearIndependent K v) :
    LinearIndependent K fun p : α × β ↦ fun q : m₁ × m₂ ↦ u p.fst q.fst * v p.snd q.snd := by
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rw [Fintype.linearIndependent_iff] at hu hv ⊢
  intro c hc ⟨a, b⟩
  have hq (q₂ : m₂) : ∑ j : β, c (a, j) * v j q₂ = 0 := by
    refine hu (fun i ↦ ∑ j : β, c (i, j) * v j q₂) (funext fun q₁ ↦ ?_) a
    have h0 := congr_fun hc (q₁, q₂)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fintype.sum_prod_type, Finset.sum_mul] at h0 ⊢
    refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    ring
  exact hv (fun j ↦ c (a, j)) (funext fun q₂ ↦ by simpa [Finset.sum_apply] using hq q₂) b

/-- A matrix over a field with finitely many columns has `A.rank` linearly independent columns. -/
private theorem exists_linearIndependent_col {K m n : Type*} [Field K] [Finite n]
    (A : Matrix m n K) :
    ∃ (r : ℕ) (f : Fin r → n), r = A.rank ∧ LinearIndependent K fun i ↦ A.col (f i) := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent K (Set.range A.col)
  have : Fintype s := ((Set.finite_range A.col).subset hs).fintype
  have hrange : Set.range ((↑) : s → m → K) = s := by ext x; simp
  have hcard : Fintype.card s = A.rank := by
    have h1 := finrank_span_eq_card hli
    rw [hrange] at h1
    rw [← finrank_span_range_col, ← hspan, h1]
  let e : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  have hmem (i : Fin (Fintype.card s)) : (e i : m → K) ∈ Set.range A.col := hs (e i).property
  choose f hf using hmem
  refine ⟨Fintype.card s, f, hcard, ?_⟩
  have hcomp : (fun i ↦ A.col (f i)) = ((↑) : s → m → K) ∘ e := funext hf
  rw [hcomp]
  exact hli.comp e e.injective

/-- The rank of a Kronecker product is at most the product of the ranks. -/
private theorem rank_kronecker_le {K m₁ n₁ m₂ n₂ : Type*} [Field K] [Finite n₁] [Finite n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  classical
  have : Fintype n₁ := Fintype.ofFinite n₁
  have : Fintype n₂ := Fintype.ofFinite n₂
  obtain ⟨L₁, R₁, hA⟩ := A.exists_eq_mul_fin_rank
  obtain ⟨L₂, R₂, hB⟩ := B.exists_eq_mul_fin_rank
  calc
    (A ⊗ₖ B).rank = ((L₁ ⊗ₖ L₂) * (R₁ ⊗ₖ R₂)).rank := by
      congr 1
      rw [← mul_kronecker_mul, ← hA, ← hB]
    _ ≤ (L₁ ⊗ₖ L₂).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := (L₁ ⊗ₖ L₂).rank_le_card_width
    _ = A.rank * B.rank := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The rank of a Kronecker product is at least the product of the ranks. -/
private theorem le_rank_kronecker {K m₁ n₁ m₂ n₂ : Type*} [Field K] [Finite n₁] [Finite n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    A.rank * B.rank ≤ (A ⊗ₖ B).rank := by
  classical
  obtain ⟨rA, f, hrA, hf⟩ := exists_linearIndependent_col A
  obtain ⟨rB, g, hrB, hg⟩ := exists_linearIndependent_col B
  have hli0 := linearIndependent_prod_mul hf hg
  have hcol : (fun p : Fin rA × Fin rB ↦ (A ⊗ₖ B).col (f p.fst, g p.snd)) =
      fun p q ↦ A.col (f p.fst) q.fst * B.col (g p.snd) q.snd := by
    funext p q
    simp [col]
  have hli : LinearIndependent K fun p : Fin rA × Fin rB ↦
      (A ⊗ₖ B).col (f p.fst, g p.snd) := by
    rw [hcol]
    exact hli0
  have hle : Submodule.span K (Set.range fun p : Fin rA × Fin rB ↦
      (A ⊗ₖ B).col (f p.fst, g p.snd)) ≤ Submodule.span K (Set.range (A ⊗ₖ B).col) := by
    rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨(f p.fst, g p.snd), rfl⟩
  have : Module.Finite K (Submodule.span K (Set.range (A ⊗ₖ B).col)) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  have hcard := (finrank_span_eq_card hli).symm.trans_le (Submodule.finrank_mono hle)
  rw [← hrA, ← hrB]
  simpa only [finrank_span_range_col, Fintype.card_prod, Fintype.card_fin] using hcard

/-- Over a field, the rank of the Kronecker product of two matrices with finitely many columns
equals the product of their ranks. -/
theorem rank_kronecker {K m₁ n₁ m₂ n₂ : Type*} [Field K] [Finite n₁] [Finite n₂]
    (A : Matrix m₁ n₁ K) (B : Matrix m₂ n₂ K) :
    (A ⊗ₖ B).rank = A.rank * B.rank :=
  le_antisymm (rank_kronecker_le A B) (le_rank_kronecker A B)

/-- The rank of `1 ⊗ₖ B` is the dimension of the identity factor times the rank of `B`. -/
theorem rank_one_kronecker {K m m₂ n₂ : Type*} [Field K] [Fintype m] [DecidableEq m]
    [Finite n₂] (B : Matrix m₂ n₂ K) :
    ((1 : Matrix m m K) ⊗ₖ B).rank = Fintype.card m * B.rank := by
  rw [rank_kronecker, rank_one]

/-! ### Submultiplicativity of rank under partial traces -/

/-- Every matrix `M` over a field with finitely many rows and columns is fixed on the left by a
product `U * W` factoring through `Fin M.rank`. -/
private theorem exists_mul_mul_eq_self {K m n : Type*} [Field K] [Fintype m] [Finite n]
    (M : Matrix m n K) :
    ∃ (U : Matrix m (Fin M.rank) K) (W : Matrix (Fin M.rank) m K), U * W * M = M := by
  classical
  have : Fintype n := Fintype.ofFinite n
  obtain ⟨L, R, hM⟩ := M.exists_eq_mul_fin_rank
  have hL : L.rank = Fintype.card (Fin M.rank) :=
    le_antisymm L.rank_le_card_width
      (by rw [Fintype.card_fin]; exact (congrArg Matrix.rank hM).trans_le (rank_mul_le_left L R))
  have hLinj : Function.Injective L.mulVec := (rank_eq_card_iff_mulVec_injective L).mp hL
  obtain ⟨g, hg⟩ := L.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hLinj)
  refine ⟨L, LinearMap.toMatrix' g, ?_⟩
  have hWL : LinearMap.toMatrix' g * L = 1 := by
    rw [← Matrix.toMatrix'_mulVecLin L, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  calc
    L * LinearMap.toMatrix' g * M
        = L * LinearMap.toMatrix' g * (L * R) := congrArg (L * LinearMap.toMatrix' g * ·) hM
    _ = L * (LinearMap.toMatrix' g * L) * R := by simp only [Matrix.mul_assoc]
    _ = L * R := by rw [hWL, Matrix.mul_one]
    _ = M := hM.symm

/-- Over a star-ordered field, if `P` fixes `A * Aᴴ` on the left then `P` fixes `A` on the left. -/
private theorem mul_eq_self_of_mul_self_mul_conjTranspose {R m k : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype k]
    {P : Matrix m m R} {A : Matrix m k R} (hP : P * (A * Aᴴ) = A * Aᴴ) :
    P * A = A := by
  classical
  set X : Matrix m k R := (1 - P) * A
  have hXX : Xᴴᴴ * Xᴴ = 0 := by
    rw [conjTranspose_conjTranspose]
    calc
      X * Xᴴ = ((1 - P) * (A * Aᴴ)) * (1 - P)ᴴ := by
        simp only [X, conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, hP, sub_self, Matrix.zero_mul]
  have hXh : Xᴴ = 0 := ext_iff_mulVec.mpr fun v ↦ by
    rw [zero_mulVec]
    exact (conjTranspose_mul_self_mulVec_eq_zero Xᴴ v).mp (by rw [hXX, zero_mulVec])
  have hX : X = 0 := by simpa using congrArg conjTranspose hXh
  simpa [X, Matrix.sub_mul, sub_eq_zero, eq_comm] using hX

/-- If `P` fixes `(N * Nᴴ).partialTraceRight` on the left, then `P ⊗ₖ 1` fixes `N` on the left. -/
private theorem kronecker_one_mul_eq_self_of_mul_partialTraceRight {R m n k : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq n] {P : Matrix m m R} {N : Matrix (m × n) k R}
    (hP : P * (N * Nᴴ).partialTraceRight = (N * Nᴴ).partialTraceRight) :
    (P ⊗ₖ (1 : Matrix n n R)) * N = N := by
  let N_L : Matrix m (n × k) R := Matrix.of fun i p ↦ N (i, p.fst) p.snd
  have hNL : N_L * N_Lᴴ = (N * Nᴴ).partialTraceRight := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, N_L, of_apply, partialTraceRight_apply,
      Fintype.sum_prod_type]
  have hfix : P * N_L = N_L :=
    mul_eq_self_of_mul_self_mul_conjTranspose (hNL.symm ▸ hP)
  ext ⟨i, b⟩ s
  have h1 := congrFun (congrFun hfix i) (b, s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, N_L, of_apply] at h1 ⊢
  exact h1

/-- If `P` fixes `(N * Nᴴ).partialTraceLeft` on the left, then `1 ⊗ₖ P` fixes `N` on the left. -/
private theorem one_kronecker_mul_eq_self_of_mul_partialTraceLeft {R m n k : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq m] {P : Matrix n n R} {N : Matrix (m × n) k R}
    (hP : P * (N * Nᴴ).partialTraceLeft = (N * Nᴴ).partialTraceLeft) :
    ((1 : Matrix m m R) ⊗ₖ P) * N = N := by
  let N_R : Matrix n (m × k) R := Matrix.of fun b p ↦ N (p.fst, b) p.snd
  have hNR : N_R * N_Rᴴ = (N * Nᴴ).partialTraceLeft := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, conjTranspose_apply, N_R, of_apply, partialTraceLeft_apply,
      Fintype.sum_prod_type]
  have hfix : P * N_R = N_R :=
    mul_eq_self_of_mul_self_mul_conjTranspose (hNR.symm ▸ hP)
  ext ⟨i, b⟩ s
  have h1 := congrFun (congrFun hfix b) (i, s)
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, N_R, of_apply] at h1 ⊢
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact h1

/-- **Submultiplicativity of rank under partial traces** for a Gram matrix `N * Nᴴ` over a
star-ordered field: `(N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank *
(N * Nᴴ).partialTraceLeft.rank`. -/
theorem rank_self_mul_conjTranspose_le_rank_partialTrace {R m n k : Type*} [Field R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype k]
    (N : Matrix (m × n) k R) :
    (N * Nᴴ).rank ≤ (N * Nᴴ).partialTraceRight.rank * (N * Nᴴ).partialTraceLeft.rank := by
  classical
  obtain ⟨U₁, W₁, h₁⟩ := exists_mul_mul_eq_self (N * Nᴴ).partialTraceRight
  obtain ⟨U₂, W₂, h₂⟩ := exists_mul_mul_eq_self (N * Nᴴ).partialTraceLeft
  have hL := kronecker_one_mul_eq_self_of_mul_partialTraceRight h₁
  have hR := one_kronecker_mul_eq_self_of_mul_partialTraceLeft h₂
  have hfix : (U₁ ⊗ₖ U₂) * ((W₁ ⊗ₖ W₂) * N) = N := by
    calc
      (U₁ ⊗ₖ U₂) * ((W₁ ⊗ₖ W₂) * N)
          = ((U₁ * W₁) ⊗ₖ (U₂ * W₂)) * N := by rw [← Matrix.mul_assoc, ← mul_kronecker_mul]
      _ = (((U₁ * W₁) ⊗ₖ 1) * (1 ⊗ₖ (U₂ * W₂))) * N := by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
      _ = N := by rw [Matrix.mul_assoc, hR, hL]
  conv_lhs => rw [rank_self_mul_conjTranspose, ← hfix]
  exact (rank_mul_le_left _ _).trans <| by
    simpa only [Fintype.card_prod, Fintype.card_fin] using (U₁ ⊗ₖ U₂).rank_le_card_width

/-- **Submultiplicativity of rank under partial traces** for a positive semidefinite bipartite
matrix over `ℝ` or `ℂ`: `ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank`. -/
theorem PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft {𝕜 m n : Type*}
    [RCLike 𝕜] [Fintype m] [Fintype n] {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) :
    ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank := by
  classical
  open scoped MatrixOrder in
  obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have hρeq : Aᴴ * Aᴴᴴ = ρ := by
    rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose, ← hA]
  simpa only [hρeq] using rank_self_mul_conjTranspose_le_rank_partialTrace Aᴴ

end Matrix

namespace Submodule

/-! ### Auxiliary constructions for the quantum Singleton bound -/

section Auxiliary

/-- Every complex subspace `Q` of `α → ℂ` admits an orthonormal family indexed by
`Fin (finrank ℂ Q)`. -/
private theorem exists_orthonormal_finrank {α : Type*} [Fintype α] (Q : Submodule ℂ (α → ℂ)) :
    ∃ ψ : Fin (finrank ℂ Q) → α → ℂ, (∀ r, ψ r ∈ Q) ∧
      ∀ r₁ r₂, star (ψ r₁) ⬝ᵥ ψ r₂ = if r₁ = r₂ then 1 else 0 := by
  let eL := WithLp.linearEquiv 2 ℂ (α → ℂ)
  let Q' : Submodule ℂ (EuclideanSpace ℂ α) := Q.comap eL.toLinearMap
  have hfin : finrank ℂ Q' = finrank ℂ Q := by
    have hmap : Q'.map eL.toLinearMap = Q :=
      Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)
    rw [← hmap, LinearEquiv.finrank_map_eq]
  let b := stdOrthonormalBasis ℂ Q'
  let eqv : Fin (finrank ℂ Q) ≃ Fin (finrank ℂ Q') := finCongr hfin.symm
  refine ⟨fun r ↦ ((b (eqv r) : Q') : EuclideanSpace ℂ α).ofLp, fun r ↦ ?_, fun r₁ r₂ ↦ ?_⟩
  · simpa [Q', eL, WithLp.coe_linearEquiv] using Submodule.mem_comap.mp (b (eqv r)).property
  · rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, ← Submodule.coe_inner,
      orthonormal_iff_ite.mp b.orthonormal (eqv r₁) (eqv r₂)]
    simp [eqv.injective.eq_iff]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For disjoint sets `A` and `B`, `B` and `(A ∪ B)ᶜ` are disjoint. -/
private theorem disjoint_compl_union_right {A B : Finset ι} :
    Disjoint B (A ∪ B)ᶜ :=
  disjoint_compl_right.mono_right (compl_le_compl Finset.subset_union_right)

/-- For disjoint sets `A` and `B`, `B ∪ (A ∪ B)ᶜ = Aᶜ`. -/
private theorem union_compl_union_eq_compl {A B : Finset ι} (hAB : Disjoint A B) :
    B ∪ (A ∪ B)ᶜ = Aᶜ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_compl]
  exact ⟨fun h hA ↦ h.elim (Finset.disjoint_left.mp hAB hA) fun h' ↦ h' (Or.inl hA),
    fun hA ↦ by by_cases hB : i ∈ B <;> simp [hA, hB]⟩

/-- Splitting the complement of a set `S` of qubits into two disjoint sets `T₁` and `T₂` with
`T₁ ∪ T₂ = Sᶜ` yields an equivalence on configurations outside `S`. -/
private def splitCompl {S T₁ T₂ : Finset ι} (h12 : Disjoint T₁ T₂) (hU : T₁ ∪ T₂ = Sᶜ) :
    ({i // i ∉ S} → ZMod 2) ≃ (T₁ → ZMod 2) × (T₂ → ZMod 2) where
  toFun u :=
    (fun ⟨i, hi⟩ ↦ u ⟨i, Finset.mem_compl.mp (hU ▸ Finset.mem_union_left T₂ hi)⟩,
     fun ⟨i, hi⟩ ↦ u ⟨i, Finset.mem_compl.mp (hU ▸ Finset.mem_union_right T₁ hi)⟩)
  invFun p := fun ⟨i, hi⟩ ↦
    if h1 : i ∈ T₁ then p.fst ⟨i, h1⟩
    else p.snd ⟨i, by
      have hmem : i ∈ T₁ ∪ T₂ := hU.symm ▸ Finset.mem_compl.mpr hi
      exact (Finset.mem_union.mp hmem).resolve_left h1⟩
  left_inv u := by
    funext ⟨i, hi⟩
    by_cases h1 : i ∈ T₁ <;> simp [h1]
  right_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · have h1 : i ∉ T₁ := Finset.disjoint_right.mp h12 hi
      simp [h1]

/-- Evaluation of the inverse of `Equiv.piEquivPiSubtypeProd` combined with `splitCompl`. -/
private theorem piEquiv_symm_splitCompl_symm {S T₁ T₂ : Finset ι} (h12 : Disjoint T₁ T₂)
    (hU : T₁ ∪ T₂ = Sᶜ) (x : S → ZMod 2) (y : T₁ → ZMod 2) (z : T₂ → ZMod 2) (i : ι) :
    (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ ZMod 2).symm
        (x, (splitCompl h12 hU).symm (y, z)) i =
      if hS : i ∈ S then x ⟨i, hS⟩
      else if h1 : i ∈ T₁ then y ⟨i, h1⟩
      else z ⟨i, by
        have hmem : i ∈ T₁ ∪ T₂ := hU.symm ▸ Finset.mem_compl.mpr hS
        exact (Finset.mem_union.mp hmem).resolve_left h1⟩ := by
  by_cases hS : i ∈ S
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hS]
  · simp [Equiv.piEquivPiSubtypeProd_symm_apply, hS, splitCompl]

/-- Regrouping a configuration from `(A, (B, C))` to `(B, (A, C))` gives the same element of
`ι → ZMod 2`. -/
private theorem piEquiv_symm_swap_AB {A B : Finset ι} (hAB : Disjoint A B)
    (hAC : Disjoint A (A ∪ B)ᶜ) (hUAC : A ∪ (A ∪ B)ᶜ = Bᶜ)
    (a : A → ZMod 2) (b : B → ZMod 2) (c : ↥(A ∪ B)ᶜ → ZMod 2) :
    (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm
        (a, (splitCompl disjoint_compl_union_right (union_compl_union_eq_compl hAB)).symm (b, c)) =
      (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ ↦ ZMod 2).symm
        (b, (splitCompl hAC hUAC).symm (a, c)) := by
  funext i
  rw [piEquiv_symm_splitCompl_symm, piEquiv_symm_splitCompl_symm]
  by_cases hA : i ∈ A
  · simp [hA, Finset.disjoint_left.mp hAB hA]
  · by_cases hB : i ∈ B <;> simp [hA, hB]

/-- Regrouping a configuration from `(A, (B, C))` to `(C, (A, B))` gives the same element of
`ι → ZMod 2`. -/
private theorem piEquiv_symm_rot_C {A B : Finset ι} (hAB : Disjoint A B)
    (a : A → ZMod 2) (b : B → ZMod 2) (c : ↥(A ∪ B)ᶜ → ZMod 2) :
    (Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm
        (a, (splitCompl disjoint_compl_union_right (union_compl_union_eq_compl hAB)).symm (b, c)) =
      (Equiv.piEquivPiSubtypeProd (· ∈ (A ∪ B)ᶜ) fun _ ↦ ZMod 2).symm
        (c, (splitCompl hAB (compl_compl (A ∪ B)).symm).symm (a, b)) := by
  funext i
  rw [piEquiv_symm_splitCompl_symm, piEquiv_symm_splitCompl_symm]
  by_cases hA : i ∈ A
  · simp [hA]
  · by_cases hB : i ∈ B <;> simp [hA, hB]

/-- The unnormalized reduced density matrix of a family `ψ` on a subset `S` of qubits, obtained
by summing `star (ψ r (a₁, u)) * ψ r (a₂, u)` over `r` and configurations outside `S`. -/
private noncomputable def reducedMat {R : Type*} [Fintype R] (ψ : R → (ι → ZMod 2) → ℂ)
    (S : Finset ι) : Matrix (S → ZMod 2) (S → ZMod 2) ℂ :=
  Matrix.of fun a₁ a₂ ↦
    ∑ r : R, ∑ u : {i // i ∉ S} → ZMod 2,
      star (ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ ZMod 2).symm (a₁, u))) *
        ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ ZMod 2).symm (a₂, u))

/-- The state matrix of an orthonormal family `ψ` across the cut `A` vs `Aᶜ`: rows are indexed by
`R × (A → ZMod 2)` and columns by `{i // i ∉ A} → ZMod 2`. -/
private noncomputable def stateMat {R : Type*} (ψ : R → (ι → ZMod 2) → ℂ) (A : Finset ι) :
    Matrix (R × (A → ZMod 2)) ({i // i ∉ A} → ZMod 2) ℂ :=
  Matrix.of fun p u ↦
    ψ p.fst ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm (p.snd, u))

/-- For a nonempty orthonormal family `ψ`, the reduced matrix on any subset `S` of qubits has
positive rank (its trace equals `Fintype.card R`). -/
private theorem rank_reducedMat_pos {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    {ψ : R → (ι → ZMod 2) → ℂ}
    (hψo : ∀ r₁ r₂, star (ψ r₁) ⬝ᵥ ψ r₂ = if r₁ = r₂ then 1 else 0) (S : Finset ι) :
    0 < (reducedMat ψ S).rank := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ ZMod 2
  have htr : (reducedMat ψ S).trace = Fintype.card R := by
    simp only [Matrix.trace, Matrix.diag, reducedMat, of_apply]
    rw [Finset.sum_comm]
    have hterm (r : R) :
        ∑ a : S → ZMod 2, ∑ u : {i // i ∉ S} → ZMod 2,
          star (ψ r (e.symm (a, u))) * ψ r (e.symm (a, u)) = 1 := by
      rw [← Fintype.sum_prod_type', e.symm.sum_comp fun s ↦ star (ψ r s) * ψ r s]
      simpa [dotProduct] using hψo r r
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
    simp
  have hne : reducedMat ψ S ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at htr
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero htr.symm
  exact Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hne)

/-- The `((r₁, a₁), (r₂, a₂))` entry of `stateMat ψ A * (stateMat ψ A)ᴴ` equals the matrix element
`⟨ψ r₂, (A.localOp |a₂⟩⟨a₁|) ψ r₁⟩`. -/
private theorem stateMat_mul_conjTranspose_apply {R : Type*} (ψ : R → (ι → ZMod 2) → ℂ)
    (A : Finset ι) (r₁ r₂ : R) (a₁ a₂ : A → ZMod 2) :
    (stateMat ψ A * (stateMat ψ A)ᴴ) (r₁, a₁) (r₂, a₂) =
      star (ψ r₂) ⬝ᵥ (A.localOp (Matrix.single a₂ a₁ 1) *ᵥ ψ r₁) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2
  have hre := A.reindex_localOp (Matrix.single a₂ a₁ (1 : ℂ))
  have hdot : star (ψ r₂) ⬝ᵥ (A.localOp (Matrix.single a₂ a₁ 1) *ᵥ ψ r₁) =
      star (ψ r₂ ∘ e.symm) ⬝ᵥ
        ((Matrix.single a₂ a₁ (1 : ℂ) ⊗ₖ (1 : Matrix ({i // i ∉ A} → ZMod 2) _ ℂ)) *ᵥ
          (ψ r₁ ∘ e.symm)) := by
    rw [← hre, reindex_apply]
    simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply, Pi.star_apply]
    rw [← e.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ congrArg _ ?_
    rw [← e.symm.sum_comp]
  rw [hdot]
  simp only [dotProduct, mulVec, Function.comp_apply, Pi.star_apply, Fintype.sum_prod_type,
    kronecker_apply, Matrix.single, Matrix.one_apply, of_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mul_apply,
    conjTranspose_apply, stateMat, ite_and]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
    Finset.sum_const_zero, mul_ite, mul_zero]
  exact Finset.sum_congr rfl fun u _ ↦ mul_comm (ψ r₁ (e.symm (a₁, u))) _

/-- If `Q` detects every local operator on `A`, then `stateMat ψ A * (stateMat ψ A)ᴴ` factors as
`1 ⊗ₖ ρ` and `reducedMat ψ A = (Fintype.card R : ℂ) • ρᵀ`. -/
private theorem stateMat_mul_conjTranspose_eq_one_kronecker {R : Type*} [Fintype R]
    [DecidableEq R] [Nonempty R] {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)}
    {ψ : R → (ι → ZMod 2) → ℂ} (hψQ : ∀ r, ψ r ∈ Q)
    (hψo : ∀ r₁ r₂, star (ψ r₁) ⬝ᵥ ψ r₂ = if r₁ = r₂ then 1 else 0)
    {A : Finset ι} (hA : ∀ x, Q.IsDetectable (A.localOp x)) :
    ∃ ρ : Matrix (A → ZMod 2) (A → ZMod 2) ℂ,
      stateMat ψ A * (stateMat ψ A)ᴴ = 1 ⊗ₖ ρ ∧
        reducedMat ψ A = (Fintype.card R : ℂ) • ρᵀ := by
  let r₀ : R := Classical.arbitrary R
  have hr₀ : star (ψ r₀) ⬝ᵥ ψ r₀ = 1 := by simpa using hψo r₀ r₀
  let ρ : Matrix (A → ZMod 2) (A → ZMod 2) ℂ :=
    Matrix.of fun a₁ a₂ ↦ (stateMat ψ A * (stateMat ψ A)ᴴ) (r₀, a₁) (r₀, a₂)
  have hfac : stateMat ψ A * (stateMat ψ A)ᴴ = 1 ⊗ₖ ρ := by
    ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
    rw [stateMat_mul_conjTranspose_apply,
      (hA (Matrix.single a₂ a₁ 1)).dotProduct_mulVec_eq (hψQ r₀) hr₀ (hψQ r₂) (hψQ r₁),
      ← stateMat_mul_conjTranspose_apply, hψo r₂ r₁]
    simp only [kronecker_apply, Matrix.one_apply, ρ, of_apply]
    by_cases h : r₁ = r₂ <;> simp [h, eq_comm]
  refine ⟨ρ, hfac, ?_⟩
  ext a₁ a₂
  have hent (r : R) :
      ∑ u : {i // i ∉ A} → ZMod 2,
        star (ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm (a₁, u))) *
          ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm (a₂, u)) = ρ a₂ a₁ := by
    have h := congrFun (congrFun hfac (r, a₂)) (r, a₁)
    simp only [Matrix.mul_apply, conjTranspose_apply, stateMat, of_apply, kronecker_apply,
      Matrix.one_apply, ↓reduceIte, one_mul] at h
    exact (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _).trans h
  simp only [reducedMat, of_apply, Matrix.smul_apply, transpose_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun r _ ↦ hent r]
  simp

/-- For disjoint `A` and `B`, reindexing `(stateMat ψ A)ᴴ` along the split of `Aᶜ` into `B` and
`C = (A ∪ B)ᶜ` yields a matrix `N` whose partial traces of `N * Nᴴ` are `reducedMat ψ B` and
`reducedMat ψ C`. -/
private theorem partialTrace_stateMat_conjTranspose {R : Type*} [Fintype R]
    (ψ : R → (ι → ZMod 2) → ℂ) {A B : Finset ι} (hAB : Disjoint A B) :
    let eBC := splitCompl disjoint_compl_union_right (union_compl_union_eq_compl hAB)
    let N : Matrix ((B → ZMod 2) × (↥(A ∪ B)ᶜ → ZMod 2)) (R × (A → ZMod 2)) ℂ :=
      (stateMat ψ A)ᴴ.submatrix eBC.symm id
    (N * Nᴴ).partialTraceRight = reducedMat ψ B ∧
      (N * Nᴴ).partialTraceLeft = reducedMat ψ (A ∪ B)ᶜ := by
  intro eBC N
  have hAC : Disjoint A (A ∪ B)ᶜ :=
    disjoint_compl_right.mono_right (compl_le_compl Finset.subset_union_left)
  have hUAC : A ∪ (A ∪ B)ᶜ = Bᶜ := by
    rw [Finset.union_comm A B]
    exact union_compl_union_eq_compl hAB.symm
  constructor
  · ext b₁ b₂
    simp only [partialTraceRight_apply, Matrix.mul_apply, N, submatrix_apply, conjTranspose_apply,
      id_eq, stateMat, of_apply, Fintype.sum_prod_type, star_star, reducedMat]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm, ← Fintype.sum_prod_type',
      ← (splitCompl hAC hUAC).symm.sum_comp (fun v ↦
        star (ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ ↦ ZMod 2).symm (b₁, v))) *
          ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ ↦ ZMod 2).symm (b₂, v)))]
    exact Finset.sum_congr rfl fun ⟨a, c⟩ _ ↦ by
      rw [piEquiv_symm_swap_AB hAB hAC hUAC a b₁ c, piEquiv_symm_swap_AB hAB hAC hUAC a b₂ c]
  · ext c₁ c₂
    simp only [partialTraceLeft_apply, Matrix.mul_apply, N, submatrix_apply, conjTranspose_apply,
      id_eq, stateMat, of_apply, Fintype.sum_prod_type, star_star, reducedMat]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm, ← Fintype.sum_prod_type',
      ← (splitCompl hAB (compl_compl (A ∪ B)).symm).symm.sum_comp (fun v ↦
        star (ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ (A ∪ B)ᶜ) fun _ ↦ ZMod 2).symm (c₁, v))) *
          ψ r ((Equiv.piEquivPiSubtypeProd (· ∈ (A ∪ B)ᶜ) fun _ ↦ ZMod 2).symm (c₂, v)))]
    exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ by
      rw [piEquiv_symm_rot_C hAB a b c₁, piEquiv_symm_rot_C hAB a b c₂]

/-- Core rank inequality for a single side of the tripartite split: if `Q` detects every local
operator on `A` and `A` is disjoint from `B`, then `|R| * rank (reducedMat ψ A) ≤
rank (reducedMat ψ B) * rank (reducedMat ψ (A ∪ B)ᶜ)`. -/
private theorem card_mul_rank_reducedMat_le {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
    {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {ψ : R → (ι → ZMod 2) → ℂ}
    (hψQ : ∀ r, ψ r ∈ Q)
    (hψo : ∀ r₁ r₂, star (ψ r₁) ⬝ᵥ ψ r₂ = if r₁ = r₂ then 1 else 0)
    {A B : Finset ι} (hAB : Disjoint A B)
    (hA : ∀ x, Q.IsDetectable (A.localOp x)) :
    Fintype.card R * (reducedMat ψ A).rank ≤
      (reducedMat ψ B).rank * (reducedMat ψ (A ∪ B)ᶜ).rank := by
  obtain ⟨ρ, hfac, hredA⟩ := stateMat_mul_conjTranspose_eq_one_kronecker hψQ hψo hA
  have hcard0 : (Fintype.card R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hrankA : (reducedMat ψ A).rank = ρ.rank := by
    rw [hredA, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hcard0),
      Matrix.rank_transpose]
  let eBC := splitCompl disjoint_compl_union_right (union_compl_union_eq_compl hAB)
  let N : Matrix ((B → ZMod 2) × (↥(A ∪ B)ᶜ → ZMod 2)) (R × (A → ZMod 2)) ℂ :=
    (stateMat ψ A)ᴴ.submatrix eBC.symm id
  obtain ⟨hptR, hptL⟩ := partialTrace_stateMat_conjTranspose ψ hAB
  have hrankN : (N * Nᴴ).rank = Fintype.card R * (reducedMat ψ A).rank := by
    have hre : N = Matrix.reindex eBC (Equiv.refl _) (stateMat ψ A)ᴴ := rfl
    rw [Matrix.rank_self_mul_conjTranspose, hre, Matrix.rank_reindex, Matrix.rank_conjTranspose,
      ← Matrix.rank_self_mul_conjTranspose, hfac, Matrix.rank_one_kronecker, hrankA]
  have hsub := Matrix.rank_self_mul_conjTranspose_le_rank_partialTrace N
  rw [hrankN, hptR, hptL] at hsub
  exact hsub

end Auxiliary

/-! ### The quantum Singleton bound -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Disjoint case of the tripartite quantum Singleton bound: if `A` and `B` are disjoint and `Q`
detects every operator acting only on `A` and every operator acting only on `B`, then
`dim Q ≤ 2 ^ |(A ∪ B)ᶜ|`. -/
private theorem finrank_le_two_pow_card_compl_union_of_disjoint
    {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {A B : Finset ι} (hAB : Disjoint A B)
    (hA : ∀ x, Q.IsDetectable (A.localOp x))
    (hB : ∀ y, Q.IsDetectable (B.localOp y)) :
    finrank ℂ Q ≤ 2 ^ (A ∪ B)ᶜ.card := by
  rcases Nat.eq_zero_or_pos (finrank ℂ Q) with h0 | hpos
  · simp [h0]
  have : Nonempty (Fin (finrank ℂ Q)) := ⟨⟨0, hpos⟩⟩
  obtain ⟨ψ, hψQ, hψo⟩ := exists_orthonormal_finrank Q
  have h1 := card_mul_rank_reducedMat_le hψQ hψo hAB hA
  have h2 := card_mul_rank_reducedMat_le hψQ hψo hAB.symm hB
  rw [Finset.union_comm B A] at h2
  simp only [Fintype.card_fin] at h1 h2
  have hposA : 0 < (reducedMat ψ A).rank := rank_reducedMat_pos hψo A
  have hposB : 0 < (reducedMat ψ B).rank := rank_reducedMat_pos hψo B
  have hsq : finrank ℂ Q * finrank ℂ Q ≤
      (reducedMat ψ (A ∪ B)ᶜ).rank * (reducedMat ψ (A ∪ B)ᶜ).rank := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hposA hposB)
    calc
      finrank ℂ Q * finrank ℂ Q * ((reducedMat ψ A).rank * (reducedMat ψ B).rank)
          = (finrank ℂ Q * (reducedMat ψ A).rank) * (finrank ℂ Q * (reducedMat ψ B).rank) := by
            ring
      _ ≤ ((reducedMat ψ B).rank * (reducedMat ψ (A ∪ B)ᶜ).rank) *
            ((reducedMat ψ A).rank * (reducedMat ψ (A ∪ B)ᶜ).rank) := Nat.mul_le_mul h1 h2
      _ = (reducedMat ψ (A ∪ B)ᶜ).rank * (reducedMat ψ (A ∪ B)ᶜ).rank *
            ((reducedMat ψ A).rank * (reducedMat ψ B).rank) := by ring
  have hK : finrank ℂ Q ≤ (reducedMat ψ (A ∪ B)ᶜ).rank := by nlinarith [hsq]
  refine hK.trans <| (reducedMat ψ (A ∪ B)ᶜ).rank_le_card_height.trans_eq ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]

/-- **Tripartite quantum Singleton bound.** If `A` and `B` are sets of qubits (not necessarily
disjoint) and the code `Q` detects every operator acting only on `A` and every operator acting
only on `B`, then `dim Q ≤ 2 ^ |(A ∪ B)ᶜ|`. No lower bound on `dim Q` is needed. -/
theorem finrank_le_two_pow_card_compl_union {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)}
    {A B : Finset ι} (hA : ∀ x, Q.IsDetectable (A.localOp x))
    (hB : ∀ y, Q.IsDetectable (B.localOp y)) :
    finrank ℂ Q ≤ 2 ^ (A ∪ B)ᶜ.card := by
  have hB' : ∀ y, Q.IsDetectable ((B \ A).localOp y) := fun y ↦ by
    rw [← Finset.localOp_inclusion Finset.sdiff_subset]
    exact hB _
  simpa only [Finset.union_sdiff_self_eq_union] using
    finrank_le_two_pow_card_compl_union_of_disjoint disjoint_sdiff_self_right hA hB'

/-- **The quantum Singleton bound.** A code `Q` of dimension at least `2` that detects every Pauli
error of weight at most `t` satisfies `dim Q * 4 ^ t ≤ 2 ^ |ι|`. -/
theorem finrank_mul_four_pow_le {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {t : ℕ}
    (hK : 2 ≤ finrank ℂ Q) (hQ : Q.DetectsUpTo t) :
    finrank ℂ Q * 4 ^ t ≤ 2 ^ Fintype.card ι := by
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := min t (Fintype.card ι))
    (by rw [Finset.card_univ]; exact Nat.min_le_right _ _)
  obtain ⟨B, hBAc, hBcard⟩ := Finset.exists_subset_card_eq
    (s := Aᶜ) (n := min t (Fintype.card ι - A.card))
    (by rw [Finset.card_compl]; exact Nat.min_le_right _ _)
  have hAB : Disjoint A B := disjoint_compl_right.mono_right hBAc
  have hC : finrank ℂ Q ≤ 2 ^ (A ∪ B)ᶜ.card :=
    finrank_le_two_pow_card_compl_union
      (hQ.isDetectable_localOp (hAcard.le.trans (Nat.min_le_left _ _)))
      (hQ.isDetectable_localOp (hBcard.le.trans (Nat.min_le_left _ _)))
  have hCcard : (A ∪ B)ᶜ.card = Fintype.card ι - (A.card + B.card) := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hAB]
  have h2t : 2 * t < Fintype.card ι := by
    by_contra hle
    have hC0 : (A ∪ B)ᶜ.card = 0 := by omega
    rw [hC0, pow_zero] at hC
    omega
  have hCeq : (A ∪ B)ᶜ.card = Fintype.card ι - 2 * t := by omega
  rw [hCeq] at hC
  calc
    finrank ℂ Q * 4 ^ t ≤ 2 ^ (Fintype.card ι - 2 * t) * 4 ^ t :=
      Nat.mul_le_mul_right _ hC
    _ = 2 ^ (Fintype.card ι - 2 * t) * 2 ^ (2 * t) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    _ = 2 ^ Fintype.card ι := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]

/-- A code of dimension at least `2` that detects every Pauli error of weight at most `t` requires
strictly more than `2 * t` qubits. -/
theorem two_mul_lt_card_of_detectsUpTo {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {t : ℕ}
    (hK : 2 ≤ finrank ℂ Q) (hQ : Q.DetectsUpTo t) :
    2 * t < Fintype.card ι := by
  have h := finrank_mul_four_pow_le hK hQ
  have h2 : 2 ^ (2 * t + 1) ≤ 2 ^ Fintype.card ι := by
    calc
      2 ^ (2 * t + 1) = 2 * 4 ^ t := by
        rw [pow_succ', show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ finrank ℂ Q * 4 ^ t := Nat.mul_le_mul_right _ hK
      _ ≤ 2 ^ Fintype.card ι := h
  have hlt := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2
  omega

/-- The `[[n, k, d]]` form of the quantum Singleton bound: a code of dimension `2 ^ k` (`1 ≤ k`)
that detects every Pauli error of weight at most `t` satisfies `k + 2 * t ≤ |ι|`. -/
theorem add_two_mul_le_card_of_finrank_eq_two_pow {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)}
    {k t : ℕ} (hk : 1 ≤ k) (hdim : finrank ℂ Q = 2 ^ k) (hQ : Q.DetectsUpTo t) :
    k + 2 * t ≤ Fintype.card ι := by
  have hK : 2 ≤ finrank ℂ Q := by
    rw [hdim]
    exact (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hk)
  have h := finrank_mul_four_pow_le hK hQ
  rw [hdim, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h

/-- **The quantum Singleton bound for error-correcting codes** (Knill–Laflamme, Theorem 5.1): a
code of dimension at least `2` that corrects every Pauli error of weight at most `e` satisfies
`dim Q * 16 ^ e ≤ 2 ^ |ι|`. -/
theorem finrank_mul_sixteen_pow_le_of_isCorrectable {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {e : ℕ}
    (hK : 2 ≤ finrank ℂ Q)
    (hQ : Q.IsCorrectable
      (fun v : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.fst v.snd ≤ e} ↦
        TauCeti.pauliOp v.val.fst v.val.snd)) :
    finrank ℂ Q * 16 ^ e ≤ 2 ^ Fintype.card ι := by
  have hdet : Q.DetectsUpTo (2 * e) := (isCorrectable_pauliOp_iff Q e).mp hQ
  have h := finrank_mul_four_pow_le hK hdet
  simpa only [pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num] using h

/-- A code of dimension at least `2` that corrects every Pauli error of weight at most `e` requires
strictly more than `4 * e` qubits. -/
theorem four_mul_lt_card_of_isCorrectable {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {e : ℕ}
    (hK : 2 ≤ finrank ℂ Q)
    (hQ : Q.IsCorrectable
      (fun v : {v : (ι → ZMod 2) × (ι → ZMod 2) // TauCeti.pauliWeight v.fst v.snd ≤ e} ↦
        TauCeti.pauliOp v.val.fst v.val.snd)) :
    4 * e < Fintype.card ι := by
  have hdet : Q.DetectsUpTo (2 * e) := (isCorrectable_pauliOp_iff Q e).mp hQ
  have h := two_mul_lt_card_of_detectsUpTo hK hdet
  omega

end Submodule

/-! ### Sharpness and parameter checks -/

section Examples

/-- Sharpness of `2 ≤ finrank ℂ Q` in `Submodule.finrank_mul_four_pow_le`: on one qubit, the
one-dimensional line spanned by `e_0` detects every Pauli error of weight at most `1`, yet
`1 * 4 ^ 1 > 2 ^ 1`. -/
example :
    ∃ Q : Submodule ℂ ((Fin 1 → ZMod 2) → ℂ),
      finrank ℂ Q = 1 ∧ Q.DetectsUpTo 1 ∧ ¬ (finrank ℂ Q * 4 ^ 1 ≤ 2 ^ Fintype.card (Fin 1)) := by
  let v : (Fin 1 → ZMod 2) → ℂ := Pi.single (0 : Fin 1 → ZMod 2) 1
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  let Q : Submodule ℂ ((Fin 1 → ZMod 2) → ℂ) := Submodule.span ℂ {v}
  have hdim : finrank ℂ Q = 1 := finrank_span_singleton hv
  refine ⟨Q, hdim, Submodule.detectsUpTo_iff.mpr fun a b _ ↦
    Submodule.isDetectable_of_finrank_le_one hdim.le _, ?_⟩
  simp [hdim]

/-- Sharpness of `2 ≤ finrank ℂ Q` in `Submodule.two_mul_lt_card_of_detectsUpTo` at dimension `0`:
the zero code `⊥` on one qubit detects every Pauli error of weight at most `1`, yet
`¬ (2 * 1 < 1)`. -/
example :
    let Q : Submodule ℂ ((Fin 1 → ZMod 2) → ℂ) := ⊥
    finrank ℂ Q = 0 ∧ Q.DetectsUpTo 1 ∧ ¬ (2 * 1 < Fintype.card (Fin 1)) := by
  refine ⟨finrank_bot ℂ _, Submodule.detectsUpTo_iff.mpr fun a b _ ↦
    Submodule.isDetectable_of_finrank_le_one (by simp) _, ?_⟩
  simp

/-- Sharpness of `PosSemidef` in
`Matrix.PosSemidef.rank_le_rank_partialTraceRight_mul_rank_partialTraceLeft`: on two qubits,
`X ⊗ₖ X` is Hermitian of rank `4`, while both partial traces vanish (rank `0`). -/
example :
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := X ⊗ₖ X
    ρ.IsHermitian ∧ ¬ (ρ.rank ≤ ρ.partialTraceRight.rank * ρ.partialTraceLeft.rank) := by
  intro X ρ
  have hXH : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have htrX : X.trace = 0 := by simp [X, Matrix.trace, Fin.sum_univ_two]
  have hX2 : X * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hXrank : X.rank = 2 := by
    refine le_antisymm (by simpa using X.rank_le_card_width) ?_
    calc
      2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := by simp
      _ = (X * X).rank := by rw [hX2]
      _ ≤ X.rank := Matrix.rank_mul_le_left X X
  refine ⟨by rw [Matrix.IsHermitian, conjTranspose_kronecker, hXH.eq], ?_⟩
  simp [ρ, Matrix.rank_kronecker, hXrank, htrX]

/-- At `t = 0`, the bound `dim Q * 4 ^ 0 ≤ 2 ^ n` reduces to `dim Q ≤ 2 ^ n` and holds without
assuming `2 ≤ finrank ℂ Q`. -/
example {n : ℕ} (Q : Submodule ℂ ((Fin n → ZMod 2) → ℂ)) :
    finrank ℂ Q * 4 ^ 0 ≤ 2 ^ n := by
  simpa [Fintype.card_fun, ZMod.card] using Submodule.finrank_le Q

/-- Nonexistence of a `[[4, 1, 3]]` code: no code on `4` qubits of dimension at least `2` detects
every Pauli error of weight at most `2` (since `2 * 4 ^ 2 = 32 > 16 = 2 ^ 4`). -/
example (Q : Submodule ℂ ((Fin 4 → ZMod 2) → ℂ)) (hK : 2 ≤ finrank ℂ Q) :
    ¬ Q.DetectsUpTo 2 := fun hQ ↦ by
  have h := Submodule.finrank_mul_four_pow_le hK hQ
  simp only [Fintype.card_fin] at h
  omega

/-- Parameter check for `[[4, 2, 2]]`: on `4` qubits, a code of dimension at least `2` detecting
every Pauli error of weight at most `1` has dimension at most `4`, attaining equality at
`4 * 4 ^ 1 = 2 ^ 4`. -/
example (Q : Submodule ℂ ((Fin 4 → ZMod 2) → ℂ)) (hK : 2 ≤ finrank ℂ Q)
    (hQ : Q.DetectsUpTo 1) : finrank ℂ Q ≤ 4 := by
  have h := Submodule.finrank_mul_four_pow_le hK hQ
  simp only [Fintype.card_fin] at h
  omega

/-- Parameter check for `[[5, 1, 3]]`: on `5` qubits, a code of dimension at least `2` detecting
every Pauli error of weight at most `2` has dimension at most `2`, attaining equality at
`2 * 4 ^ 2 = 2 ^ 5`. -/
example (Q : Submodule ℂ ((Fin 5 → ZMod 2) → ℂ)) (hK : 2 ≤ finrank ℂ Q)
    (hQ : Q.DetectsUpTo 2) : finrank ℂ Q ≤ 2 := by
  have h := Submodule.finrank_mul_four_pow_le hK hQ
  simp only [Fintype.card_fin] at h
  omega

end Examples
