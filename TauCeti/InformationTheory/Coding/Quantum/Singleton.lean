/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Quantum.LocalOperator
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Kronecker
import TauCeti.LinearAlgebra.Matrix.Rank.PartialTrace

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
requiring no von Neumann entropy or spectral calculus:

1. **Tripartite bound** (`Submodule.finrank_le_two_pow_card_compl_union`): given sets of qubits
   `A` and `B` (first reduced to the disjoint pair `A` and `B \ A`) such that `Q` detects every
   local operator on `A` and every local operator on `B`, an orthonormal basis
   `ψ : Fin K → (ι → ZMod 2) → ℂ` of `Q` (`Submodule.exists_orthonormal_expansion`) determines a
   state matrix `M` from `Fin K × (A → ZMod 2)` to `{i // i ∉ A} → ZMod 2`. Detectability on `A`
   gives `M * Mᴴ = 1 ⊗ₖ ρ_A`, so `M.rank = K * rank (reducedMat ψ A)` via
   `Matrix.rank_kronecker` and `Matrix.rank_one`, while splitting `{i // i ∉ A}` into `B \ A`
   and `C = (A ∪ B)ᶜ` identifies the partial traces of `Mᴴ * M` with the reduced matrices on
   `B \ A` and `C`. Submultiplicativity of rank under partial traces
   (`Matrix.rank_self_mul_conjTranspose_le_rank_partialTrace`) gives
   `K * rank_A ≤ rank_{B \ A} * rank_C` and symmetrically `K * rank_{B \ A} ≤ rank_A * rank_C`;
   multiplying and cancelling `rank_A * rank_{B \ A} > 0` yields `K ≤ rank_C ≤ 2 ^ |C|`.
2. **Quantum Singleton bound**: taking `|A| = min t |ι|` and `|B| = min t (|ι| - |A|)` gives
   `K ≤ 2 ^ |(A ∪ B)ᶜ|`. When `K ≥ 2`, `(A ∪ B)ᶜ` cannot be empty, so `2 * t < |ι|`,
   `|(A ∪ B)ᶜ| = |ι| - 2 * t`, and `K * 4 ^ t ≤ 2 ^ |ι|`.

## Main results

* `Submodule.finrank_le_two_pow_card_compl_union`: tripartite erasure Singleton bound
  `finrank ℂ Q ≤ 2 ^ (A ∪ B)ᶜ.card`.
* `Submodule.finrank_mul_four_pow_le`: **the quantum Singleton bound**
  `finrank ℂ Q * 4 ^ t ≤ 2 ^ Fintype.card ι`.
* `Submodule.two_mul_lt_card_of_detectsUpTo`: `2 * t < Fintype.card ι`.
* `Submodule.add_two_mul_le_card_of_finrank_eq_two_pow`: `k + 2 * t ≤ Fintype.card ι`.
* `Submodule.finrank_mul_sixteen_pow_le_of_isCorrectable`:
  `finrank ℂ Q * 16 ^ e ≤ 2 ^ Fintype.card ι` for codes correcting Pauli errors of weight `≤ e`.
* `Submodule.four_mul_lt_card_of_isCorrectable`: `4 * e < Fintype.card ι` for codes correcting
  Pauli errors of weight `≤ e`.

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

namespace Submodule

/-! ### Auxiliary constructions for the quantum Singleton bound -/

section Auxiliary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For sets `A` and `B`, `B` and `(A ∪ B)ᶜ` are disjoint. -/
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
    ({i // i ∉ S} → ZMod 2) ≃ (T₁ → ZMod 2) × (T₂ → ZMod 2) :=
  ((Equiv.subtypeEquivRight fun i ↦ by rw [hU, Finset.mem_compl]).arrowCongr (.refl (ZMod 2))).trans
    (Equiv.piFinsetUnion (fun _ ↦ ZMod 2) h12).symm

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
  · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, hS, ↓reduceDIte, splitCompl,
      Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
      Equiv.refl_symm]
    by_cases h1 : i ∈ T₁
    · simp only [h1, ↓reduceDIte]
      exact Equiv.piFinsetUnion_left (fun _ ↦ ZMod 2) h12 h1 _
    · simp only [h1, ↓reduceDIte]
      have h2 : i ∈ T₂ :=
        (Finset.mem_union.mp (hU.symm ▸ Finset.mem_compl.mpr hS)).resolve_left h1
      exact Equiv.piFinsetUnion_right (fun _ ↦ ZMod 2) h12 h2 _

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

/-- The state matrix of a family `ψ` across the cut `A` vs `Aᶜ`: rows are indexed by
`R × (A → ZMod 2)` and columns by `{i // i ∉ A} → ZMod 2`. -/
private noncomputable def stateMat {R : Type*} (ψ : R → (ι → ZMod 2) → ℂ) (A : Finset ι) :
    Matrix (R × (A → ZMod 2)) ({i // i ∉ A} → ZMod 2) ℂ :=
  Matrix.of fun p u ↦
    ψ p.fst ((Equiv.piEquivPiSubtypeProd (· ∈ A) fun _ ↦ ZMod 2).symm (p.snd, u))

/-- For a nonempty family `ψ` of unit vectors, the reduced matrix on any subset `S` of qubits has
positive rank (its trace equals `Fintype.card R`). -/
private theorem rank_reducedMat_pos {R : Type*} [Fintype R] [Nonempty R]
    {ψ : R → (ι → ZMod 2) → ℂ} (hψ : ∀ r, star (ψ r) ⬝ᵥ ψ r = 1) (S : Finset ι) :
    0 < (reducedMat ψ S).rank := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ ↦ ZMod 2
  have htr : (reducedMat ψ S).trace = Fintype.card R := by
    simp only [Matrix.trace, Matrix.diag, reducedMat, of_apply]
    rw [Finset.sum_comm]
    have hterm (r : R) :
        ∑ a : S → ZMod 2, ∑ u : {i // i ∉ S} → ZMod 2,
          star (ψ r (e.symm (a, u))) * ψ r (e.symm (a, u)) = 1 := by
      rw [← Fintype.sum_prod_type', e.symm.sum_comp fun s ↦ star (ψ r s) * ψ r s]
      exact hψ r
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
    [DecidableEq R] {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)}
    {ψ : R → (ι → ZMod 2) → ℂ} (hψQ : ∀ r, ψ r ∈ Q)
    (hψo : ∀ r₁ r₂, star (ψ r₁) ⬝ᵥ ψ r₂ = if r₁ = r₂ then 1 else 0)
    {A : Finset ι} (hA : ∀ x, Q.IsDetectable (A.localOp x)) :
    ∃ ρ : Matrix (A → ZMod 2) (A → ZMod 2) ℂ,
      stateMat ψ A * (stateMat ψ A)ᴴ = 1 ⊗ₖ ρ ∧
        reducedMat ψ A = (Fintype.card R : ℂ) • ρᵀ := by
  rcases isEmpty_or_nonempty R with hR | hR
  · refine ⟨0, ?_, ?_⟩
    · ext ⟨r, _⟩ _; exact isEmptyElim r
    · ext a₁ a₂; simp [reducedMat]
  obtain ⟨r₀⟩ := hR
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
private theorem card_mul_rank_reducedMat_le {R : Type*} [Fintype R] [DecidableEq R]
    {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {ψ : R → (ι → ZMod 2) → ℂ}
    (hψQ : ∀ r, ψ r ∈ Q)
    (hψo : ∀ r₁ r₂, star (ψ r₁) ⬝ᵥ ψ r₂ = if r₁ = r₂ then 1 else 0)
    {A B : Finset ι} (hAB : Disjoint A B)
    (hA : ∀ x, Q.IsDetectable (A.localOp x)) :
    Fintype.card R * (reducedMat ψ A).rank ≤
      (reducedMat ψ B).rank * (reducedMat ψ (A ∪ B)ᶜ).rank := by
  rcases isEmpty_or_nonempty R with hR | hR
  · simp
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
      ← Matrix.rank_self_mul_conjTranspose, hfac, Matrix.rank_kronecker, Matrix.rank_one, hrankA]
  have hsub := Matrix.rank_self_mul_conjTranspose_le_rank_partialTrace N
  rw [hrankN, hptR, hptL] at hsub
  exact hsub

end Auxiliary

/-! ### The quantum Singleton bound -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Tripartite quantum Singleton bound.** If `A` and `B` are sets of qubits (not necessarily
disjoint) and the code `Q` detects every operator acting only on `A` and every operator acting
only on `B`, then `dim Q ≤ 2 ^ |(A ∪ B)ᶜ|`. No lower bound on `dim Q` is needed. -/
theorem finrank_le_two_pow_card_compl_union {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)}
    {A B : Finset ι} (hA : ∀ x, Q.IsDetectable (A.localOp x))
    (hB : ∀ y, Q.IsDetectable (B.localOp y)) :
    finrank ℂ Q ≤ 2 ^ (A ∪ B)ᶜ.card := by
  rcases Nat.eq_zero_or_pos (finrank ℂ Q) with h0 | hpos
  · simp [h0]
  set B' := B \ A
  have hAB' : Disjoint A B' := disjoint_sdiff_self_right
  have hB' : ∀ y, Q.IsDetectable (B'.localOp y) := fun y ↦ by
    rw [← Finset.localOp_inclusion Finset.sdiff_subset]
    exact hB _
  have : Nonempty (Fin (finrank ℂ Q)) := ⟨⟨0, hpos⟩⟩
  obtain ⟨ψ, hψQ, hψo, -⟩ := Q.exists_orthonormal_expansion
  have h1 := card_mul_rank_reducedMat_le hψQ hψo hAB' hA
  have h2 := card_mul_rank_reducedMat_le hψQ hψo hAB'.symm hB'
  rw [Finset.union_comm B' A] at h2
  simp only [Fintype.card_fin] at h1 h2
  have hunit : ∀ r, star (ψ r) ⬝ᵥ ψ r = 1 := fun r ↦ by simpa using hψo r r
  have hposA : 0 < (reducedMat ψ A).rank := rank_reducedMat_pos hunit A
  have hposB : 0 < (reducedMat ψ B').rank := rank_reducedMat_pos hunit B'
  have hsq : finrank ℂ Q * finrank ℂ Q ≤
      (reducedMat ψ (A ∪ B')ᶜ).rank * (reducedMat ψ (A ∪ B')ᶜ).rank := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos hposA hposB)
    calc
      finrank ℂ Q * finrank ℂ Q * ((reducedMat ψ A).rank * (reducedMat ψ B').rank)
          = (finrank ℂ Q * (reducedMat ψ A).rank) * (finrank ℂ Q * (reducedMat ψ B').rank) := by
            ring
      _ ≤ ((reducedMat ψ B').rank * (reducedMat ψ (A ∪ B')ᶜ).rank) *
            ((reducedMat ψ A).rank * (reducedMat ψ (A ∪ B')ᶜ).rank) := Nat.mul_le_mul h1 h2
      _ = (reducedMat ψ (A ∪ B')ᶜ).rank * (reducedMat ψ (A ∪ B')ᶜ).rank *
            ((reducedMat ψ A).rank * (reducedMat ψ B').rank) := by ring
  have hK : finrank ℂ Q ≤ (reducedMat ψ (A ∪ B')ᶜ).rank := by nlinarith [hsq]
  refine hK.trans <| (reducedMat ψ (A ∪ B')ᶜ).rank_le_card_height.trans_eq ?_
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Finset.union_sdiff_self_eq_union]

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
